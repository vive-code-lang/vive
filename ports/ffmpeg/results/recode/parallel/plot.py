"""Plot the paired timing intervals in a three-arm benchmark receipt."""
import argparse
import json
from pathlib import Path

import matplotlib.pyplot as plt


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("result",type=Path)
    p.add_argument("output",type=Path)
    args = p.parse_args()
    rows = json.loads(args.result.read_bytes())["summary"]
    fig, ax = plt.subplots(figsize=(7,3.5))
    fig.subplots_adjust(left=.25,right=.98,top=.88,bottom=.29)
    labels = ["48×32 · 9 pictures", "320×192 · 96 pictures", "640×360 · 72 pictures"]
    ax.axvline(1,color="#53615b",linestyle="--",linewidth=1)
    for pair, name, offset, shape, color in (
        ("parallel/serial","Relative to serial Vive",-.11,"o","#14604e"),
        ("parallel/stock","Relative to stock FFmpeg",.11,"s","#93520d"),
    ):
        for i, case in enumerate(("short","medium","large")):
            ratio = rows[case]["wall_ratios"][pair]
            v = ratio["median"]
            lo, hi = ratio["bootstrap_95"]
            ax.errorbar(v,i+offset,xerr=[[v-lo],[hi-v]],fmt=shape,markersize=6,capsize=4,
                        color=color,linewidth=1.8,label=name if not i else None)
    ax.set(yticks=range(3),yticklabels=labels,ylim=(2.4,-.4),xlim=(.60,1.105),
           xlabel="Two-worker wall time / comparison wall time")
    ax.set_title("Whole-command wall time on Apple M5 Max",loc="left",fontweight="bold")
    ax.grid(axis="x",alpha=.17)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    fig.legend(loc="lower center",bbox_to_anchor=(.58,.015),ncol=2,frameon=False)
    fig.savefig(args.output,dpi=160,facecolor="white")


if __name__ == "__main__":
    main()
