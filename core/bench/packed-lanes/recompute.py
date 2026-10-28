"""Print paired timings from the complete registered FFmpeg sample archive."""

import gzip
import json
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles


def main():
    directory = Path(__file__).with_name('results')
    cohort = json.loads((directory / 'cohort.json').read_text())
    samples = directory / 'ffmpeg-samples.jsonl.gz'
    sibling = str(cohort['parked_sibling'])
    cells = defaultdict(list)
    with gzip.open(samples, 'rt') as source:
        for line in source:
            row = json.loads(line)
            cells[row.pop('cell')].append(row)

    print('cell\tmetric\tnumerator\tdenominator\tmedian\tq1\tq3\tfaster\taccepted\trejected')
    pairs = [('selected', 'base'), ('selected', 'native'), ('compact', 'selected')]
    for name, rows in sorted(cells.items()):
        accepted = []
        rejected = 0
        for row in rows:
            quiet = all(s['cpu_busy_idle_ticks'][sibling][0] == 0 for s in row['samples'].values())
            assert row['quiet'] == quiet
            if row['warmup']:
                continue
            if quiet:
                accepted.append(row)
            else:
                rejected += 1
        assert [r['group'] for r in accepted] == list(range(1, cohort['accepted_per_cell'] + 1))
        for metric in ('cpu_ns', 'wall_ns'):
            for numerator, denominator in pairs:
                ratios = [r['samples'][numerator][metric] / r['samples'][denominator][metric]
                          for r in accepted]
                q1, _, q3 = quantiles(ratios, n=4, method='inclusive')
                print(name, metric, numerator, denominator, f'{median(ratios):.6f}',
                      f'{q1:.6f}', f'{q3:.6f}', sum(x < 1 for x in ratios), len(ratios),
                      rejected, sep='\t')


if __name__ == '__main__':
    main()
