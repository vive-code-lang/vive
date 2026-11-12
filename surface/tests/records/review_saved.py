"""Compare saved record replay bytes with independent literal packets, offline."""
import argparse
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def review(root, packet):
    cases = json.loads((packet / 'CASES.json').read_text())
    report = json.loads((root / 'report.json').read_text())
    require(report['status'] == 'passed' and report['first_failure'] is None,
            'saved producer did not finish successfully')
    units = cases.get('accepted') or [
        {'id': Path(source).stem, 'source': source, 'files': {'source.vive': source}}
        for source in dict.fromkeys(row['source'] for row in cases['behaviors'])]
    expected_observations = []
    for strategy in ('inline', 'shared'):
        for unit in units:
            rows = [row for row in cases['behaviors'] if
                    (row.get('accepted') == unit['id'] if 'accepted' in cases
                     else row['source'] == unit['source'])]
            require(bool(rows), 'unit has no behavior rows: ' + unit['id'])
            label = strategy + '-' + unit['id']
            for destination, source in unit['files'].items():
                require((root / label / destination).read_bytes() == (packet / source).read_bytes(),
                        label + ': saved Source differs from the literal packet')
            for target in ('Reference', 'O0', 'O2'):
                suffix = '-reference' if target == 'Reference' else '-' + target
                observed = [json.loads(line) for line in
                            (root / (label + suffix + '.stdout')).read_text().splitlines()]
                expected = ([row.get('expected_reference', {'status': row['expected']['status'],
                              'words': [] if row['expected']['value'] is None else [row['expected']['value']],
                              'allocation_attempts': 0, 'elements_held': 0, 'fault': None})
                             for row in rows] if target == 'Reference'
                            else [row['expected'] for row in rows])
                require(observed == expected, label + ': ' + target + ' saved rows differ')
                expected_observations.append(dict(label=label, target=target, count=len(rows), passed=True))
    require(report['observations'] == expected_observations, 'saved observation inventory differs')
    require(bool(report['commands']) and all(row['returncode'] == 0 for row in report['commands']),
            'saved producer contains a failed command')
    return {'status': 'passed', 'saved_base': report['base'],
            'reference': sum(row['count'] for row in expected_observations if row['target'] == 'Reference'),
            'native': sum(row['count'] for row in expected_observations if row['target'] != 'Reference'),
            'scope': 'saved rows and literal Source bytes; no target execution or source qualification'}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path)
    cli.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
    args = cli.parse_args()
    print(json.dumps(review(args.root, args.packet), sort_keys=True))


if __name__ == '__main__':
    main()
