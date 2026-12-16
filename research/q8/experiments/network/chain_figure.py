"""Draw the two four-player networks recorded in examples.csv."""

import csv
import math
import pathlib

import matplotlib
import matplotlib.axes
import matplotlib.patches
from matplotlib import pyplot as plt

import enumerate_networks

matplotlib.use('Agg')

HERE = pathlib.Path(__file__).resolve().parent
POSITIONS = ((0, 0), (1.15, .46), (2.3, 0), (1.15, -.46))
RADIUS = .128
BLUE = '#075886'
GRAY = '#727A80'
INK = '#263238'


# Coordinates stay explicit to make endpoint clearance inspectable.
# pylint: disable=too-many-locals,invalid-name
def draw_graph(axis: matplotlib.axes.Axes, graph: int, active: int) -> None:
    """Draw physical arcs, highlight active sources, and label vertices."""
    for bit, (source, receiver) in enumerate(enumerate_networks.ARCS):
        if not graph & (1 << bit):
            continue
        x0, y0 = POSITIONS[source]
        x1, y1 = POSITIONS[receiver]
        length = math.hypot(x1 - x0, y1 - y0)
        dx, dy = (x1 - x0) / length, (y1 - y0) / length
        start = (x0 + (RADIUS + .025) * dx, y0 + (RADIUS + .025) * dy)
        end = (x1 - (RADIUS + .030) * dx, y1 - (RADIUS + .030) * dy)
        source_active = bool(active & (1 << source))
        axis.add_patch(
            matplotlib.patches.FancyArrowPatch(
                start,
                end,
                arrowstyle='-|>',
                mutation_scale=11,
                linewidth=1.5 if source_active else 1.1,
                color=BLUE if source_active else GRAY,
                linestyle='-' if source_active else (0, (3, 2.5)),
                shrinkA=0,
                shrinkB=0,
                zorder=1))
    for player, (x, y) in enumerate(POSITIONS):
        source_active = bool(active & (1 << player))
        axis.add_patch(
            matplotlib.patches.Circle(
                (x, y),
                RADIUS,
                facecolor=BLUE if source_active else 'white',
                edgecolor=BLUE if source_active else GRAY,
                linewidth=1.1,
                zorder=2))
        axis.text(x,
                  y,
                  str(player + 1),
                  color='white' if source_active else INK,
                  ha='center',
                  va='center',
                  fontsize=10,
                  fontweight='semibold',
                  zorder=3)
    axis.set(xlim=(-.19, 2.49), ylim=(-.64, .64), aspect='equal')
    axis.set_axis_off()


# pylint: enable=too-many-locals,invalid-name
def main() -> None:
    """Render both cases from the exact example table to a vector PDF."""
    with (HERE / 'examples.csv').open(encoding='utf-8', newline='') as stream:
        examples = {
            row['case']: (int(row['graph_mask']), int(row['active_mask']))
            for row in csv.DictReader(stream)
            if row['coalition_mask'] == '0'
        }
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'pdf.fonttype': 42,
        'text.color': INK
    })
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 1.7))
    fig.subplots_adjust(left=.035, right=.98, top=.83, bottom=.055, wspace=.19)
    for axis, (case, title) in zip(axes, (('chain', '(a)  Chain'),
                                          ('augmented', '(b)  Added links'))):
        draw_graph(axis, *examples[case])
        axis.set_title(title,
                       loc='left',
                       fontsize=9.5,
                       fontweight='semibold',
                       pad=1.5)
    fig.savefig(HERE / 'chain-figure.pdf',
                metadata={
                    'CreationDate': None,
                    'ModDate': None
                })
    plt.close(fig)


if __name__ == '__main__':
    main()
