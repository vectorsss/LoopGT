"""Plot analytic bridge responses and the rational observations in bridge.csv.
"""

import csv
import fractions
import pathlib

import matplotlib

from matplotlib import pyplot as plt
import matplotlib.lines

import bridge

matplotlib.use('Agg')

HERE = pathlib.Path(__file__).resolve().parent


def make_figure() -> None:
    """Plot analytic bridge responses and exact permutation observations."""
    # Keep the two panels and their shared publication styles together.
    # pylint: disable=too-many-locals
    with (HERE / 'bridge.csv').open(encoding='utf-8', newline='') as stream:
        rows = list(csv.DictReader(stream))
    observed = [fractions.Fraction(row['epsilon']) for row in rows]
    if observed != [fractions.Fraction(k, 8) for k in range(9)]:
        raise ValueError(
            'The input must contain all nine bridge settings in order.')
    grid = [fractions.Fraction(k, 320) for k in range(321)]
    predictions = list(
        zip(*(bridge.predicted_block_margins(epsilon) for epsilon in grid)))
    x = list(map(float, grid))
    markers_x = list(map(float, observed))
    ink = '#24313A'
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9,
        'pdf.fonttype': 42,
        'axes.labelcolor': ink,
        'text.color': ink,
        'xtick.color': ink,
        'ytick.color': ink,
        'axes.spines.top': False,
        'axes.spines.right': False,
        'axes.edgecolor': '#71818A',
        'axes.linewidth': 0.65,
        'legend.fontsize': 8.5,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.5, 2.45))
    fig.subplots_adjust(left=.095, right=.985, top=.86, bottom=.24, wspace=.40)
    legends = []
    styles = (('left_margin', r"$m(\{1,2\})$", '#006DA8', '-', 'o', 4.2,
               'white'), ('right_margin', r"$m(\{3,4\})$", '#A54808', '--', 'D',
                          3.0, '#A54808'))
    for predicted, (column, label, color, style, marker, size,
                    face) in zip(predictions, styles):
        values = [fractions.Fraction(row[column]) for row in rows]
        if values != [predicted[int(320 * point)] for point in observed]:
            raise ValueError(f"Grid and formula disagree for {column}.")
        left.plot(x,
                  list(map(float, predicted)),
                  color=color,
                  ls=style,
                  lw=1.65)
        left.plot(markers_x,
                  list(map(float, values)),
                  color=color,
                  ls='none',
                  marker=marker,
                  ms=size,
                  mfc=face,
                  mew=.9)
        legends.append(
            matplotlib.lines.Line2D([], [],
                                    color=color,
                                    ls=style,
                                    lw=1.65,
                                    marker=marker,
                                    ms=size,
                                    mfc=face,
                                    mew=.9,
                                    label=label))
    left.legend(handles=legends,
                loc='upper left',
                frameon=False,
                borderaxespad=.15,
                handlelength=2.1,
                labelspacing=.2)
    left.set_ylabel('Monetary units')
    left.set_ylim(-.018, .42)
    left.set_yticks([0, .1, .2, .3, .4], ['0', '0.1', '0.2', '0.3', '0.4'])

    def source_two(value: fractions.Fraction) -> fractions.Fraction:
        """Return source 2 emissions at the grand-coalition optimum."""
        return max(
            fractions.Fraction(0),
            fractions.Fraction(7, 24) - fractions.Fraction(7, 12) * value)

    emissions = [
        fractions.Fraction(row['source2_grand_emission']) for row in rows
    ]
    if emissions != [source_two(point) for point in observed]:
        raise ValueError('Grid and formula disagree for source 2 emissions.')
    right.axvspan(.5, 1.0, color='#E4F1EC', lw=0, zorder=0)
    right.axvline(.5, color='#598576', ls=(0, (3, 3)), lw=.9, zorder=1)
    right.text(.75,
               .23,
               'Lower bound\nbinds',
               ha='center',
               va='center',
               color='#255849')
    right.plot(x, [float(source_two(point)) for point in grid],
               color='#006C52',
               lw=1.7)
    right.plot(markers_x,
               list(map(float, emissions)),
               color='#006C52',
               lw=0,
               marker='s',
               ms=3.7,
               mfc='white',
               mew=.9)
    right.set_ylabel('Source 2 (mass/year)')
    right.set_ylim(-.014, .315)
    right.set_yticks([0, .1, .2, .3], ['0', '0.1', '0.2', '0.3'])

    for axis, title in zip(
        (left, right),
        ('(a)  Shapley cost margins', '(b)  Grand-coalition emissions')):
        axis.set_title(title,
                       loc='left',
                       fontsize=9.5,
                       fontweight='semibold',
                       pad=6)
        axis.set_xlim(-.02, 1.02)
        axis.set_xticks([0, .25, .5, .75, 1], ['0', '0.25', '0.5', '0.75', '1'])
        axis.set_xlabel(r"Bridge intensity $\epsilon$")
        axis.tick_params(length=3, width=.65, pad=3)
        axis.set_axisbelow(True)
        axis.grid(axis='y', color='#CED7DB', lw=.55)
    fig.savefig(HERE / 'bridge-figure.pdf',
                metadata={
                    'CreationDate': None,
                    'ModDate': None
                })
    plt.close(fig)


if __name__ == '__main__':
    make_figure()
