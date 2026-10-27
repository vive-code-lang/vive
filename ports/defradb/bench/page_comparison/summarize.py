"""Print paired request-time ratios from the published per-server medians."""
import csv
from itertools import groupby
from pathlib import Path
from statistics import median, quantiles


def main():
    path = Path(__file__).with_name("blocks.tsv")
    with path.open() as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        print("study\tcase\tcontrast\tmedian\tq1\tq3\tcandidate_lower")
        for (study, case), group in groupby(rows, lambda row: (row["study"], row["case"])):
            blocks = list(group)
            for denominator in ("baseline", "rust"):
                ratios = [float(row["candidate_ns"]) / float(row[denominator + "_ns"])
                          for row in blocks]
                q1, _, q3 = quantiles(ratios, n=4, method="inclusive")
                lower = sum(ratio < 1 for ratio in ratios)
                print(f"{study}\t{case}\tcandidate/{denominator}\t{median(ratios):.6f}"
                      f"\t{q1:.6f}\t{q3:.6f}\t{lower}/{len(ratios)}")


if __name__ == "__main__":
    main()
