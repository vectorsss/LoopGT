"""Finite exact-arithmetic checks for the clipped coalition value in LoopGT Q8.
"""

from collections.abc import Mapping, Sequence
import fractions
import itertools


def coalition_value(caps: Sequence[fractions.Fraction],
                    coalition: frozenset[int], *, rho: fractions.Fraction,
                    delta: fractions.Fraction, gamma: fractions.Fraction,
                    damage: fractions.Fraction,
                    stock: fractions.Fraction) -> fractions.Fraction:
    """Evaluate one constrained coalition cost using exact rational numbers."""
    size = len(coalition)
    unit_damage = damage / (rho + delta)
    emissions = [
        max(fractions.Fraction(0),
            cap - (size if i in coalition else 1) * unit_damage / gamma)
        for i, cap in enumerate(caps)
    ]
    abatement = sum(gamma * (emissions[i] - caps[i])**2 / 2 for i in coalition)
    return (abatement + size * unit_damage *
            sum(emissions)) / rho + size * unit_damage * stock


def check_game(caps: Sequence[fractions.Fraction],
               params: Mapping[str, fractions.Fraction]) -> int:
    """Check cost submodularity for every pair in one cap profile."""
    coalitions = [
        frozenset(group)
        for k in range(len(caps) + 1)
        for group in itertools.combinations(range(len(caps)), k)
    ]
    values = {key: coalition_value(caps, key, **params) for key in coalitions}
    count = 0
    for left, right in itertools.combinations_with_replacement(coalitions, 2):
        slack = values[left] + values[right] - values[left |
                                                      right] - values[left &
                                                                      right]
        if slack < 0:
            raise AssertionError((caps, params, left, right, slack))
        count += 1
    return count


def main() -> None:
    """Run the small rational grid and print a nontrivial worked example."""
    parameters = [
        {
            'rho': fractions.Fraction(1),
            'delta': fractions.Fraction(1),
            'gamma': fractions.Fraction(1),
            'damage': fractions.Fraction(2),
            'stock': fractions.Fraction(0)
        },
        {
            'rho': fractions.Fraction(3, 2),
            'delta': fractions.Fraction(1, 2),
            'gamma': fractions.Fraction(2),
            'damage': fractions.Fraction(1),
            'stock': fractions.Fraction(5, 3)
        },
    ]
    grid = [
        fractions.Fraction(0),
        fractions.Fraction(1, 4),
        fractions.Fraction(1),
        fractions.Fraction(7, 4),
        fractions.Fraction(3)
    ]
    games = binding_games = pairs = 0
    for params in parameters:
        unit = params['damage'] / (params['gamma'] *
                                   (params['rho'] + params['delta']))
        for n in range(1, 5):
            # Relabeling players preserves all the inequalities.
            for caps in itertools.combinations_with_replacement(grid, n):
                pairs += check_game(caps, params)
                games += 1
                binding_games += min(caps) < n * unit
    print(f"{games} games ({binding_games} strictly fail InteriorEmissions), "
          f"{pairs} coalition pairs")

    caps = (fractions.Fraction(1,
                               4), fractions.Fraction(7,
                                                      4), fractions.Fraction(3))
    left, right = frozenset({0, 1}), frozenset({1, 2})
    a, b, u, i = (coalition_value(caps, group, **parameters[0])
                  for group in (left, right, left | right, left & right))
    print(f"Example: v(K)={a}, v(M)={b}, v(union)={u}, "
          f"v(intersection)={i}, slack={a+b-u-i}")


if __name__ == '__main__':
    main()
