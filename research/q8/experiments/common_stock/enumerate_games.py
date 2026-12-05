"""Exhaustive finite-grid audit of clipped coalition costs and cost allocations.

Run with Python 3.10+ and the standard library.
CSVs are written beside this file.
Caps and emission levels are stored in half units; values are stored in eighths.
"""

from collections.abc import Mapping, Sequence
import csv
import collections
import fractions
import itertools
import math
import pathlib

OUT = pathlib.Path(__file__).resolve().parent
CAP_TICKS = (1, 2, 3, 4, 6, 8, 10, 12, 14)
WITNESS = (1, 1, 2, 3)
METRICS = (
    'models',
    'equal_caps',
    'strict_grand_clipping',
    'unequal_true_shares',
    'incomparable_pairs',
    'zero_pairs',
    'positive_pairs',
    'all_pairs_strict_models',
    'squares',
    'zero_squares',
    'positive_squares',
    'proper_shapley_constraints',
    'zero_shapley_slacks',
    'all_proper_shapley_strict_models',
    'interior_efficiency_failures',
    'interior_proper_ceiling_failures',
    'equal_split_core_failures',
    'smallest_blocker_1',
    'smallest_blocker_2',
    'smallest_blocker_3',
    'smallest_blocker_4',
    'smallest_blocker_5',
)


class CoalitionSystem:
    """Precompute coalitions, marginal weights, and incomparable pairs."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.full = (1 << n) - 1
        self.masks = range(self.full + 1)
        self.members = [
            tuple(i for i in range(n) if mask & (1 << i)) for mask in self.masks
        ]
        self.sizes = [len(members) for members in self.members]
        self.incomparable = []
        for left, right in itertools.combinations(self.masks, 2):
            both = left & right
            if both not in (left, right):
                self.incomparable.append(
                    (left, right, left | right, both, left ^ right))
        self.squares = []
        for base in self.masks:
            for i, j in itertools.combinations(self.members[self.full ^ base],
                                               2):
                first, second = 1 << i, 1 << j
                self.squares.append((base, base | first, base | second,
                                     base | first | second, first | second))
        self.factorial = math.factorial(n)
        self.weights = [
            math.factorial(k) * math.factorial(n - k - 1) for k in range(n)
        ]


def values_from_emissions(caps: Sequence[int],
                          system: CoalitionSystem) -> list[int]:
    """Evaluate abatement costs and damages at the clipped profile.
    """
    values = []
    for mask in system.masks:
        size = system.sizes[mask]
        total_emissions = abatement = 0
        for i, cap in enumerate(caps):
            member = bool(mask & (1 << i))
            emissions = max(0, cap - (2 * size if member else 2))
            total_emissions += emissions
            if member:
                abatement += (cap - emissions)**2
        values.append(abatement + 4 * size * total_emissions)
    return values


def check_interior_gap(caps: Sequence[int], values: Sequence[int],
                       system: CoalitionSystem) -> int:
    """Check the exact clipping correction to the interior formula."""
    total_caps = sum(caps)
    raw = [
        4 * k * total_caps - 8 * k * (system.n - k) - 4 * k**3
        for k in range(system.n + 1)
    ]
    for mask in system.masks:
        k = system.sizes[mask]
        member_penalty = sum(
            max(0, 2 * k - caps[i])**2 for i in system.members[mask])
        outsider_penalty = 4 * k * sum(
            max(0, 2 - caps[j]) for j in system.members[system.full ^ mask])
        assert values[mask] == raw[k] + member_penalty + outsider_penalty
    return raw[-1]


def shapley_numerators(values: Sequence[int],
                       system: CoalitionSystem) -> list[int]:
    """The corresponding monetary denominator is 8*n!."""
    shares = [0] * system.n
    for base in range(system.full):
        weight = system.weights[system.sizes[base]]
        for i in system.members[system.full ^ base]:
            shares[i] += weight * (values[base | (1 << i)] - values[base])
    assert sum(shares) == system.factorial * values[-1]
    return shares


def check_pair_slacks(caps: Sequence[int], values: Sequence[int],
                      system: CoalitionSystem,
                      counts: collections.Counter[str]) -> None:
    """Audit all incomparable pairs and elementary submodular squares."""
    # Keep each threshold and exact slack visible in the same audit.
    # pylint: disable=too-many-locals
    above = [
        sum(1 << i
            for i, cap in enumerate(caps)
            if cap > 2 * k)
        for k in range(system.n + 1)
    ]
    positive_pairs = positive_squares = 0
    for left, right, union, both, exclusive in system.incomparable:
        slack = values[left] + values[right] - values[union] - values[both]
        strict = bool((above[1] & exclusive) or
                      (above[system.sizes[both]] & both))
        assert slack >= 0 and (slack > 0) == strict, (caps, left, right, slack)
        positive_pairs += slack > 0
    for base, left, right, union, entrants in system.squares:
        slack = values[left] + values[right] - values[base] - values[union]
        strict = bool((above[1] & entrants) or
                      (above[system.sizes[base]] & base))
        assert slack >= 0 and (slack > 0) == strict, (caps, base, entrants,
                                                      slack)
        positive_squares += slack > 0
    num_pairs, num_squares = len(system.incomparable), len(system.squares)
    assert (positive_pairs == num_pairs) == (system.n - above[1].bit_count()
                                             <= 1)
    counts.update(incomparable_pairs=num_pairs,
                  positive_pairs=positive_pairs,
                  zero_pairs=num_pairs - positive_pairs,
                  squares=num_squares,
                  positive_squares=positive_squares,
                  zero_squares=num_squares - positive_squares,
                  all_pairs_strict_models=int(positive_pairs == num_pairs))


def check_allocations(caps: Sequence[int], values: Sequence[int],
                      raw_total: int, shares: Sequence[int],
                      system: CoalitionSystem,
                      counts: collections.Counter[str]) -> None:
    """Check Shapley ceilings, interior charges, and equal-sharing blockers."""
    grand_cost = values[-1]
    proper = range(1, system.full)
    smallest_blocker = system.n
    zero_shapley_slacks = raw_ceiling_failures = 0
    has_positive_nash_emitter = max(caps) > 2
    for mask in proper:
        k = system.sizes[mask]
        shapley_slack = (system.factorial * values[mask] -
                         sum(shares[i] for i in system.members[mask]))
        assert shapley_slack >= 0, (caps, mask, shapley_slack)
        assert (shapley_slack > 0) == has_positive_nash_emitter, (caps, mask)
        zero_shapley_slacks += shapley_slack == 0
        raw_ceiling_failures += k * raw_total > system.n * values[mask]
        if k * grand_cost > system.n * values[mask]:
            smallest_blocker = min(smallest_blocker, k)
    assert raw_ceiling_failures == 0
    assert (grand_cost > raw_total) == (min(caps) < 2 * system.n)
    counts.update(
        proper_shapley_constraints=len(proper),
        zero_shapley_slacks=zero_shapley_slacks,
        all_proper_shapley_strict_models=int(zero_shapley_slacks == 0),
        interior_efficiency_failures=int(grand_cost != raw_total),
        interior_proper_ceiling_failures=int(raw_ceiling_failures > 0),
        unequal_true_shares=int(len(set(shares)) > 1))
    if smallest_blocker < system.n:
        counts['equal_split_core_failures'] += 1
        counts[f"smallest_blocker_{smallest_blocker}"] += 1


def write_csv(name: str, fields: Sequence[str],
              rows: Sequence[Mapping[str, object]]) -> None:
    """Write a deterministic CSV using the specified column order."""
    with (OUT / name).open('w', newline='', encoding='utf-8') as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def write_witness(values: Sequence[int], shares: Sequence[int],
                  system: CoalitionSystem) -> None:
    """Cross-check all permutations and write the worked-example ledger."""
    permutation_sums = [0] * system.n
    for order in itertools.permutations(range(system.n)):
        mask = 0
        for i in order:
            successor = mask | (1 << i)
            permutation_sums[i] += values[successor] - values[mask]
            mask = successor
    assert shares == permutation_sums
    rows = []
    for mask in sorted(system.masks,
                       key=lambda m: (system.sizes[m], system.members[m])):
        members = system.members[mask]
        value = fractions.Fraction(values[mask], 8)
        equal = fractions.Fraction(len(members) * values[-1], 8 * system.n)
        shapley = fractions.Fraction(sum(shares[i] for i in members),
                                     8 * system.factorial)
        rows.append({
            'coalition': ' '.join(str(i + 1) for i in members) or 'empty',
            'value': value,
            'equal_charge': equal,
            'equal_slack': value - equal,
            'shapley_charge': shapley,
            'shapley_slack': value - shapley
        })
    write_csv('witness.csv', list(rows[0]), rows)


def audit(caps: Sequence[int],
          system: CoalitionSystem) -> collections.Counter[str]:
    """Audit one game and return its exact event counts."""
    values = values_from_emissions(caps, system)
    raw_total = check_interior_gap(caps, values, system)
    shares = shapley_numerators(values, system)
    counts = collections.Counter(
        models=1,
        equal_caps=int(caps[0] == caps[-1]),
        strict_grand_clipping=int(min(caps) < 2 * system.n))
    check_pair_slacks(caps, values, system, counts)
    check_allocations(caps, values, raw_total, shares, system, counts)
    if caps == WITNESS:
        write_witness(values, shares, system)
    return counts


def regime(caps: Sequence[int], n: int) -> str:
    """Classify caps by their position relative to emission thresholds."""
    if min(caps) < 2:
        return 'singleton_clipping'
    if min(caps) < 2 * n:
        return 'cooperative_clipping_only'
    return 'interior_admissible'


def report(labels: Mapping[str, object],
           counts: collections.Counter[str]) -> dict[str, object]:
    """Combine stratum labels with the complete set of event counts."""
    return {**labels, **{name: counts[name] for name in METRICS}}


def main() -> None:
    """Audit all cap multisets and write the exact aggregate ledgers."""
    if not __debug__:
        raise SystemExit(
            'Run without Python optimization to enable assertions.')
    totals = collections.Counter()
    by_n, by_regime = [], []
    pooled_regimes = collections.defaultdict(collections.Counter)
    for n in range(2, 7):
        system = CoalitionSystem(n)
        local = collections.Counter()
        local_regimes = collections.defaultdict(collections.Counter)
        for caps in itertools.combinations_with_replacement(CAP_TICKS, n):
            counts = audit(caps, system)
            local.update(counts)
            local_regimes[regime(caps, n)].update(counts)
        by_n.append(report({'n': n}, local))
        totals.update(local)
        for label, counts in sorted(local_regimes.items()):
            pooled_regimes[label].update(counts)
            by_regime.append(report({'n': n, 'regime': label}, counts))
    by_n.append(report({'n': 'all'}, totals))
    for label, counts in sorted(pooled_regimes.items()):
        by_regime.append(report({'n': 'all', 'regime': label}, counts))
    write_csv('by_n.csv', ['n', *METRICS], by_n)
    write_csv('by_regime.csv', ['n', 'regime', *METRICS], by_regime)
    print(f"{totals['models']:,} games; "
          f"{totals['incomparable_pairs']:,} incomparable pairs; "
          f"{totals['squares']:,} squares; "
          f"{totals['proper_shapley_constraints']:,} proper "
          f"Shapley constraints; "
          f"{totals['equal_split_core_failures']:,} equal-split failures.")


if __name__ == '__main__':
    main()
