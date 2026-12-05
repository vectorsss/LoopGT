"""Exact four-source, two-receptor bridge experiment.
"""

from collections.abc import Mapping, Sequence
import csv
import fractions
import itertools
import math
import pathlib

RHO = fractions.Fraction(1)
DECAY = (fractions.Fraction(1), fractions.Fraction(2))
DAMAGE = ((3, 0), (2, 0), (0, 4), (0, 3))
GAMMA = (fractions.Fraction(1), fractions.Fraction(2), fractions.Fraction(3, 2),
         fractions.Fraction(3))
CAPS = (fractions.Fraction(1), fractions.Fraction(11, 12),
        fractions.Fraction(1, 2), fractions.Fraction(1))
EPSILONS = tuple(fractions.Fraction(k, 8) for k in range(9))
PLAYERS = range(len(CAPS))
GRAND = 2**len(PLAYERS) - 1
LEFT = 0b0011
RIGHT = GRAND ^ LEFT


def transport(
    epsilon: fractions.Fraction
) -> tuple[tuple[int | fractions.Fraction, ...], ...]:
    """Return receptor loadings with the bridge departing from source 2.
    """
    return ((1, fractions.Fraction(1, 2), 0, 0),
            (0, epsilon / 2, fractions.Fraction(1, 2), fractions.Fraction(3,
                                                                          4)))


def weights(
    loads: Sequence[Sequence[int | fractions.Fraction]]
) -> tuple[tuple[fractions.Fraction, ...], ...]:
    """Reduce receptor damages and decay to effective source prices."""
    return tuple(
        tuple(
            sum(d[r] * row[j] / (RHO + DECAY[r])
                for r, row in enumerate(loads))
            for j in PLAYERS)
        for d in DAMAGE)


def members(mask: int) -> list[int]:
    """Decode a coalition mask into zero-based player indices."""
    return [i for i in PLAYERS if mask & (1 << i)]


def optimized_values(
        w: Sequence[Sequence[fractions.Fraction]]) -> list[fractions.Fraction]:
    """Direct coalition costs at zero initial stocks, computed with Fractions.
    """
    values = []
    for mask in range(GRAND + 1):
        group = members(mask)
        prices = [
            sum((w[i][j]
                 for i in group), fractions.Fraction(0))
            for j in PLAYERS
        ]
        emissions = [
            max(0, CAPS[j] - (prices[j] if j in group else w[j][j]) / GAMMA[j])
            for j in PLAYERS
        ]
        abatement = sum(
            GAMMA[j] * (CAPS[j] - emissions[j])**2 / 2 for j in group)
        values.append(
            (abatement + sum(p * x for p, x in zip(prices, emissions))) / RHO)
    return values


def shapley(values: Sequence[fractions.Fraction]) -> list[fractions.Fraction]:
    """Average exact marginal costs over all orders of entry."""
    total = [fractions.Fraction(0) for _ in PLAYERS]
    for order in itertools.permutations(PLAYERS):
        prefix = 0
        for i in order:
            next_prefix = prefix | (1 << i)
            total[i] += values[next_prefix] - values[prefix]
            prefix = next_prefix
    return [x / math.factorial(len(PLAYERS)) for x in total]


def predicted_block_margins(
    epsilon: fractions.Fraction
) -> tuple[fractions.Fraction, fractions.Fraction]:
    """Independent piecewise formula from the uncapped unanimity-game expansion.
    """
    grand_loss = max(
        0,
        fractions.Fraction(7, 6) * epsilon -
        fractions.Fraction(7, 12))**2 / fractions.Fraction(4)
    triple_loss = max(
        0,
        fractions.Fraction(2, 3) * epsilon -
        fractions.Fraction(7, 12))**2 / fractions.Fraction(4)
    left = fractions.Fraction(7, 24) * epsilon + fractions.Fraction(
        41, 288) * epsilon**2 - grand_loss / 2 - triple_loss / 6
    right = fractions.Fraction(7, 48) * epsilon + fractions.Fraction(
        19, 96) * epsilon**2 - grand_loss / 2 + triple_loss / 6
    return left, right


def solve(epsilon: fractions.Fraction) -> dict[str, object]:
    """Check one bridge setting and return its exact margins."""
    w = weights(transport(epsilon))
    values = optimized_values(w)
    phi = shapley(values)
    margins = {
        mask: values[mask] - sum(phi[i] for i in members(mask))
        for mask in range(1, GRAND)
    }
    tight = {mask for mask, margin in margins.items() if margin == 0}
    if sum(phi) != values[GRAND] or tight != ({LEFT, RIGHT}
                                              if epsilon == 0 else set()):
        raise ValueError(f"Unexpected tight coalitions or allocation sum "
                         f"at epsilon={epsilon}")
    for mask, margin in margins.items():
        gap = values[mask] + values[GRAND ^ mask] - values[GRAND]
        if not margin >= gap / math.comb(len(PLAYERS), mask.bit_count()) >= 0:
            raise ValueError(
                f"Cut bound failed at epsilon={epsilon}, mask={mask}")
    predicted = predicted_block_margins(epsilon)
    if predicted != (margins[LEFT], margins[RIGHT]):
        raise ValueError(f"Bridge formula failed at epsilon={epsilon}")
    return {
        'epsilon':
            epsilon,
        'source2_grand_emission':
            max(0, CAPS[1] - sum(row[1] for row in w) / GAMMA[1]),
        'left_margin':
            margins[LEFT],
        'right_margin':
            margins[RIGHT],
        'left_formula':
            predicted[0],
        'right_formula':
            predicted[1],
        'complement_gap':
            values[LEFT] + values[RIGHT] - values[GRAND],
        'tight_proper_coalitions':
            len(tight),
        'minimum_proper_margin':
            min(margins.values())
    }


def write_csv(filename: str, rows: Sequence[Mapping[str, object]]) -> None:
    """Write ordered results to a CSV beside this module."""
    with pathlib.Path(__file__).with_name(filename).open('w',
                                                         encoding='utf-8',
                                                         newline='') as output:
        writer = csv.DictWriter(output,
                                fieldnames=rows[0].keys(),
                                lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    """Audit the rational bridge grid and write its coalition margins."""
    results = [solve(epsilon) for epsilon in EPSILONS]
    write_csv('bridge.csv', results)
    print(f"{len(results)} games, "
          f"{len(results) * (GRAND - 1)} proper-coalition checks, "
          f"{2 * len(results)} exact block-formula checks, zero failures.")
    for row in results:
        print(row['epsilon'], row['left_margin'], row['right_margin'],
              row['complement_gap'])


if __name__ == '__main__':
    main()
