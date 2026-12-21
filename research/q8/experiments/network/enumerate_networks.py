"""Enumerate the exact four-player spatial emissions design."""

import argparse
import collections
import csv
import fractions
import itertools
import math
import pathlib

N = 4
PLAYERS = range(N)
FULL = (1 << N) - 1
SUBSETS = range(FULL + 1)
PROPER = range(1, FULL)
MEMBERS = [tuple(j for j in PLAYERS if mask & (1 << j)) for mask in SUBSETS]
ARCS = [(j, i) for j in PLAYERS for i in PLAYERS if j != i]
PAIRS = [(k, m, k | m, k & m, k & ~m, m & ~k)
         for k, m in itertools.combinations(SUBSETS, 2)
         if (k & m) not in (k, m)]
ORDERS = tuple(itertools.permutations(PLAYERS))
VALUE_SCALE = 8
SHAPLEY_SCALE = VALUE_SCALE * len(ORDERS)


def outgoing_masks(physical_graph: int) -> list[int]:
    """Return a receiver mask for every source's positive external arcs."""
    outgoing = [0] * N
    for bit, (source, receiver) in enumerate(ARCS):
        if physical_graph & (1 << bit):
            outgoing[source] |= 1 << receiver
    return outgoing


def twice_pressures(outgoing: list[int]) -> list[list[int]]:
    """Return twice the damage price of every coalition at each source."""
    return [[
        2 * int(j in MEMBERS[coalition]) +
        (coalition & outgoing[j]).bit_count() for j in PLAYERS
    ] for coalition in SUBSETS]


def direct_values(caps2: list[int], pressures2: list[list[int]]) -> list[int]:
    """Evaluate abatement and damage directly at the clipped controls."""
    nash2 = [max(0, cap - 2) for cap in caps2]
    costs8 = []
    for coalition in SUBSETS:
        cost8 = 0
        for j, pressure2 in enumerate(pressures2[coalition]):
            if j in MEMBERS[coalition]:
                emission2 = max(0, caps2[j] - pressure2)
                cost8 += (caps2[j] - emission2)**2
            else:
                emission2 = nash2[j]
            cost8 += 2 * pressure2 * emission2
        costs8.append(cost8)
    return costs8


def marginal_orders(values: list[int]) -> list[list[int]]:
    """Return the exact marginal vector for each order of entry."""
    vectors = []
    for order in ORDERS:
        mask = 0
        vector = [0] * N
        for j in order:
            enlarged = mask | (1 << j)
            vector[j] = values[enlarged] - values[mask]
            mask = enlarged
        vectors.append(vector)
    return vectors


def affine_rank(vectors: list[list[int]]) -> int:
    """Eliminate marginal differences, using efficiency for the last entry."""
    origin = vectors[0]
    basis = [None] * (N - 1)
    rank = 0
    for vector in vectors[1:]:
        row = [vector[j] - origin[j] for j in range(N - 1)]
        for j, pivot in enumerate(basis):
            if row[j] == 0:
                continue
            if pivot is None:
                basis[j] = row
                rank += 1
                break
            coefficient = row[j]
            row = [pivot[j] * x - coefficient * y for x, y in zip(row, pivot)]
        if rank == N - 1:
            break
    return rank


def weak_components(outgoing: list[int]) -> list[int]:
    """Return vertex masks of the underlying undirected components."""
    unseen = FULL
    parts = []
    while unseen:
        reached = unseen & -unseen
        while True:
            expanded = reached
            for j, targets in enumerate(outgoing):
                if reached & (1 << j):
                    expanded |= targets
                if reached & targets:
                    expanded |= 1 << j
            if expanded == reached:
                break
            reached = expanded
        parts.append(reached)
        unseen &= ~reached
    return parts


def group_targets(outgoing: list[int]) -> list[int]:
    """For each coalition, return a mask of the sources that expose it."""
    return [
        sum(1 << j
            for j in PLAYERS
            if outgoing[j] & coalition)
        for coalition in SUBSETS
    ]


def arc_bound(active_out: list[int], coalition: int) -> int:
    """Return the half-sum of isolated crossing benefits in units of 1/192."""
    outside = FULL ^ coalition
    crossings = sum((targets & (outside if coalition &
                                (1 << j) else coalition)).bit_count()
                    for j, targets in enumerate(active_out))
    return crossings * (SHAPLEY_SCALE // 16)


def check(condition: bool, kind: str, *inputs: object) -> None:
    """Raise an assertion containing the failed check and its inputs."""
    if not condition:
        raise AssertionError((kind, *inputs))


# Keep the per-game checks together to expose each cost comparison.
# pylint: disable=too-many-locals,too-many-statements
def inspect_game(
    graph: int, active: int, outgoing: list[int], pressures2: list[list[int]],
    exposures: list[int], physical_connected: int
) -> tuple[int, collections.Counter[str], list[int], list[int], int]:
    """Check the graph predictions against independently evaluated costs."""
    caps2 = [3 if j in MEMBERS[active] else 1 for j in PLAYERS]
    values = direct_values(caps2, pressures2)
    vectors = marginal_orders(values)
    shares = list(map(sum, zip(*vectors)))
    check(
        sum(shares) == len(ORDERS) * values[FULL], 'efficiency', graph, active)

    active_out = [outgoing[j] if j in MEMBERS[active] else 0 for j in PLAYERS]
    components = weak_components(active_out)
    rank = affine_rank(vectors)
    check(rank == N - len(components), 'marginal rank', graph, active, rank,
          components)
    stats = collections.Counter(games=1,
                                physical_connected=physical_connected,
                                active_connected=(len(components) == 1),
                                rank_checks=1)
    maximum_gap = 0
    for coalition in PROPER:
        outside = FULL ^ coalition
        slack = len(ORDERS) * values[coalition] - sum(
            shares[j] for j in MEMBERS[coalition])
        crossing = bool((active & coalition & exposures[outside]) or
                        (active & outside & exposures[coalition]))
        check(slack >= 0 and (slack > 0) == crossing, 'cut', graph, active,
              coalition, slack)
        complement_gap = values[coalition] + values[outside] - values[FULL]
        complement_bound = (len(ORDERS) // math.comb(N, len(
            MEMBERS[coalition]))) * complement_gap
        bound = arc_bound(active_out, coalition)
        check(slack >= complement_bound, 'complement bound', graph, active,
              coalition)
        check(slack >= bound, 'crossing-arc bound', graph, active, coalition)
        if slack == bound:
            stats['bound_exact_positive' if bound >
                  0 else 'bound_exact_zero'] += 1
        else:
            stats['bound_strict'] += 1
        maximum_gap = max(maximum_gap, slack - bound)
        if bound > complement_bound:
            stats['arc_bound_larger'] += 1
        elif bound < complement_bound:
            stats['complement_bound_larger'] += 1
        else:
            stats['equal_bounds'] += 1
        stats['tight_cuts' if slack == 0 else 'strict_cuts'] += 1
    stats['all_cuts_strict'] = int(stats['tight_cuts'] == 0)
    check(stats['all_cuts_strict'] == (len(components) == 1), 'all cuts', graph,
          active)

    residual = [
        sum(1 << j
            for j in MEMBERS[common]
            if caps2[j] > pressures2[common][j])
        for common in SUBSETS
    ]
    all_strict = True
    for k, m, union, common, left, right in PAIRS:
        slack = values[k] + values[m] - values[union] - values[common]
        all_strict = all_strict and slack > 0
        exclusive = bool((active & left & exposures[right]) or
                         (active & right & exposures[left]))
        shared = bool(residual[common] & exposures[left] & exposures[right])
        check(slack >= 0 and (slack > 0) == (exclusive or shared),
              'incomparable pair', graph, active, k, m, slack)
        if exclusive and shared:
            stats['both_witnesses'] += 1
        elif exclusive:
            stats['exclusive_only'] += 1
        elif shared:
            stats['shared_only'] += 1
        else:
            stats['tied_pairs'] += 1
    complete = all((active_out[j] & (1 << i)) or (active_out[i] & (1 << j))
                   for j, i in itertools.combinations(PLAYERS, 2))
    check(all_strict == complete, 'all incomparable pairs', graph, active)
    stats['all_pairs_strict'] = int(all_strict)
    return rank, stats, values, shares, maximum_gap


# pylint: enable=too-many-locals,too-many-statements
def money(numerator: int, denominator: int) -> str:
    """Format a monetary quantity as an exact reduced fraction."""
    return str(fractions.Fraction(numerator, denominator))


def players_in(mask: int) -> str:
    """List the one-based player labels in a coalition mask."""
    return ','.join(str(j + 1) for j in MEMBERS[mask]) or 'empty'


def graph_for(arcs: list[tuple[int, int]]) -> int:
    """Encode a directed graph specified by one-based endpoint pairs."""
    return sum(1 << ARCS.index((source - 1, receiver - 1))
               for source, receiver in arcs)


def write_csv(path: pathlib.Path, rows: list[dict[str, int | str]]) -> None:
    """Write a result table with deterministic field order and newlines."""
    with path.open('w', encoding='utf-8', newline='') as handle:
        writer = csv.DictWriter(handle,
                                fieldnames=list(rows[0]),
                                lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


# The aggregate tables share counts from one exhaustive traversal.
# pylint: disable=too-many-locals
def run(output: pathlib.Path) -> None:
    """Enumerate every graph and activity pattern, then write four tables."""
    active_stats = collections.defaultdict(collections.Counter)
    ranks = collections.Counter()
    max_gaps = collections.Counter()
    examples = []
    chain = [(1, 2), (2, 3), (3, 4)]
    cases = {
        graph_for(chain): 'chain',
        graph_for(chain + [(1, 3), (1, 4)]): 'augmented'
    }
    for graph in range(1 << len(ARCS)):
        outgoing = outgoing_masks(graph)
        pressures2 = twice_pressures(outgoing)
        exposures = group_targets(outgoing)
        physical_connected = int(len(weak_components(outgoing)) == 1)
        for active in SUBSETS:
            rank, stats, values, shares, maximum_gap = inspect_game(
                graph, active, outgoing, pressures2, exposures,
                physical_connected)
            count = active.bit_count()
            max_gaps[count] = max(max_gaps[count], maximum_gap)
            active_stats[count].update(stats)
            ranks[count, rank] += 1
            if active == 1 and graph in cases:
                active_out = [outgoing[0], 0, 0, 0]
                for mask in SUBSETS:
                    total = sum(shares[j] for j in MEMBERS[mask])
                    examples.append({
                        'case':
                            cases[graph],
                        'graph_mask':
                            graph,
                        'active_mask':
                            active,
                        'dimension':
                            rank,
                        'coalition_mask':
                            mask,
                        'players':
                            players_in(mask),
                        'coalition_cost':
                            money(values[mask], VALUE_SCALE),
                        'shapley_sum':
                            money(total, SHAPLEY_SCALE),
                        'core_slack':
                            money(values[mask] * len(ORDERS) - total,
                                  SHAPLEY_SCALE),
                        'arc_bound':
                            money(arc_bound(active_out, mask), SHAPLEY_SCALE)
                    })

    active_stats['all'] = sum(active_stats.values(), collections.Counter())
    max_gaps['all'] = max(max_gaps.values())
    fields = ('games', 'physical_connected', 'active_connected',
              'all_cuts_strict', 'tight_cuts', 'strict_cuts', 'tied_pairs',
              'exclusive_only', 'shared_only', 'both_witnesses', 'rank_checks',
              'all_pairs_strict')
    summary = []
    bounds = []
    for count, stats in active_stats.items():
        check(
            stats['games'] * len(PROPER) == stats['tight_cuts'] +
            stats['strict_cuts'], 'cut total', count)
        check(
            stats['games'] * len(PAIRS) == sum(
                stats[k]
                for k in ('tied_pairs', 'exclusive_only', 'shared_only',
                          'both_witnesses')), 'pair total', count)
        summary.append({
            'active_sources': count,
            **{
                k: stats[k] for k in fields
            }
        })
        checks = stats['games'] * len(PROPER)
        check(
            checks == stats['bound_exact_positive'] +
            stats['bound_exact_zero'] + stats['bound_strict'], 'margin total',
            count)
        check(
            checks == stats['arc_bound_larger'] +
            stats['complement_bound_larger'] + stats['equal_bounds'],
            'bound comparison total', count)
        bounds.append({
            'active_sources': count,
            'cuts': checks,
            'exact_zero': stats['bound_exact_zero'],
            'exact_positive': stats['bound_exact_positive'],
            'strict': stats['bound_strict'],
            'max_slack_minus_arc_bound': money(max_gaps[count], SHAPLEY_SCALE),
            'arc_bound_larger': stats['arc_bound_larger'],
            'equal_bounds': stats['equal_bounds'],
            'complement_bound_larger': stats['complement_bound_larger']
        })
    dims = [{
        'active_sources': k,
        **{
            f"dim_{d}": ranks[k, d] for d in PLAYERS
        }
    } for k in range(N + 1)]
    dims.append({
        'active_sources': 'all',
        **{
            f"dim_{d}": sum(ranks[k, d] for k in range(N + 1)) for d in PLAYERS
        }
    })
    output.mkdir(exist_ok=True, parents=True)
    write_csv(output / 'by_activity.csv', summary)
    write_csv(output / 'bounds.csv', bounds)
    write_csv(output / 'dimensions.csv', dims)
    write_csv(output / 'examples.csv', examples)
    totals = active_stats['all']
    print(f"{totals['games']:,} games, "
          f"{totals['rank_checks']:,} exact marginal ranks, "
          f"{totals['games'] * len(PROPER):,} Shapley constraints, "
          f"{totals['games'] * len(PAIRS):,} incomparable pairs. "
          'All checks passed.')


# pylint: enable=too-many-locals
def main() -> None:
    """Enumerate the entire network design and write exact result ledgers."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',
                        type=pathlib.Path,
                        default=pathlib.Path(__file__).resolve().parent)
    run(parser.parse_args().output)


if __name__ == '__main__':
    main()
