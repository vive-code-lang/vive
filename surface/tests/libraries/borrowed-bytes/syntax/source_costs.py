"""Count frozen spellings; candidate counts do not imply compiler admission."""
import argparse
import importlib.metadata
import json
from pathlib import Path
import subprocess

import tiktoken


def measure():
    fixture = Path(__file__).with_name('readonly-access.json')
    frozen = json.loads(fixture.read_text())
    rows = []
    for case in frozen['cases']:
        counts = {}
        for name in ('cl100k_base', 'o200k_base'):
            encoder = tiktoken.get_encoding(name)
            counts[name] = {
                spelling: sum(len(encoder.encode(source))
                              for source in case[spelling].values())
                for spelling in ('control', 'candidate')
            }
        rows.append({'case': case['id'], 'counts': counts})
    totals = {}
    for name in ('cl100k_base', 'o200k_base'):
        control = sum(row['counts'][name]['control'] for row in rows)
        candidate = sum(row['counts'][name]['candidate'] for row in rows)
        totals[name] = {'control': control, 'candidate': candidate,
                        'saved': control - candidate,
                        'fraction_saved': (control - candidate) / control}
    return {
        'status': 'source-spelling-counts-only',
        'git_base': subprocess.check_output(
            ['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'source_dirty': bool(subprocess.check_output(
            ['git', 'status', '--porcelain'], text=True).strip()),
        'tiktoken_version': importlib.metadata.version('tiktoken'),
        'cases': rows, 'totals': totals,
        'candidate_compiles': 'not established; proposal is unimplemented',
        'limits': frozen['limits'],
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    report = measure()
    args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report['totals'], indent=2))
