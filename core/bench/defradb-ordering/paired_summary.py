"""Pointwise uncertainty for matched actual-planner timing ratios."""
import argparse
from collections import defaultdict
import json
from math import comb
from pathlib import Path
from statistics import median


def summarize(source, confidence, margin):
    groups = defaultdict(dict)
    for row in source['timings']:
        key = row['workload'], row['mode'], row['repeat']
        implementation = row['implementation']
        if implementation in groups[key]:
            raise ValueError(f'duplicate timing: {key}, {implementation}')
        groups[key][implementation] = row['elapsed_ns'] / row['iterations']
    cells = []
    for workload, mode in sorted({key[:2] for key in groups}):
        rounds = [values for key, values in sorted(groups.items()) if key[:2] == (workload, mode)]
        for control in ['rust-original', 'rust-shortcircuit']:
            ratios = [values['vive-host'] / values[control] for values in rounds]
            n = len(ratios)
            ordered = sorted(ratios)
            # P(sample[k] >= population median), with one-based k.
            rank = next((k for k in range(1, n + 1)
                         if sum(comb(n, j) for j in range(k)) / 2**n >= confidence), None)
            upper = ordered[rank - 1] if rank is not None else None
            cells.append(dict(workload=workload, mode=mode, control=control,
                              pairs=n, median_ratio=median(ratios), ratios=ratios,
                              upper=upper,
                              one_sided_coverage=sum(comb(n, j) for j in range(rank)) / 2**n
                              if rank is not None else None,
                              upper_within_margin=upper is not None and upper <= margin))
    return dict(scope=source['scope'], confidence=confidence, slowdown_margin=margin,
                method='Exact binomial order-statistic bounds on each population median of paired Vive/control ratios; no trimming or pooling.',
                limitations='Pointwise bounds assume independent, stationary continuous ratios. Shared-host dependence or drift may violate these assumptions. Bounds are not simultaneous across all cells.',
                cells=cells)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--confidence', type=float, default=.95)
    parser.add_argument('--margin', type=float, default=1.05)
    args = parser.parse_args()
    result = summarize(json.loads(args.input.read_text()), args.confidence, args.margin)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    for cell in result['cells']:
        if cell['workload'].endswith('16-forward'):
            print(cell['workload'], cell['mode'], cell['control'],
                  f"median={cell['median_ratio']:.4f} upper={cell['upper']:.4f}")


if __name__ == '__main__':
    main()
