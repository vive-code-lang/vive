"""Verify current admission, separately from proposed byte-access spellings."""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[5]
    frozen = json.loads(Path(__file__).with_name('readonly-access.json').read_text())
    artifacts = args.artifacts.resolve()
    artifacts.mkdir(parents=True, exist_ok=False)
    report = {
        'status': 'running',
        'git_base': subprocess.check_output(
            ['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
        'source_dirty': bool(subprocess.check_output(
            ['git', 'status', '--porcelain'], cwd=root, text=True).strip()),
        'receipts': [],
        'limits': 'Public Source checks and checked provider queries only; '
                  'no generated client admission, runtime or proposed syntax implementation.',
    }
    output = artifacts / 'report.json'
    try:
        for case in frozen['cases']:
            for spelling in ('control', 'candidate'):
                folder = artifacts / case['id'] / spelling
                folder.mkdir(parents=True)
                for name, source in case[spelling].items():
                    path = folder / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(source)
                command = ['./surface/vive', 'check', str(folder / 'source.vive')]
                if case['provider']:
                    command += ['--core-library', case['provider'], '--core-query',
                                'compiled', '--lake', str(args.lake.resolve())]
                result = subprocess.run(command, cwd=root, text=True,
                                        capture_output=True, timeout=30)
                receipt = dict(case=case['id'], spelling=spelling,
                               argv=[arg.replace(str(artifacts), '$ARTIFACTS')
                                     .replace(str(root), '$VIVE_ROOT') for arg in command],
                               exit_code=result.returncode,
                               stdout=result.stdout, stderr=result.stderr)
                report['receipts'].append(receipt)
                output.write_text(json.dumps(report, indent=2) + '\n')
                expected = (case['current_candidate'] if spelling == 'candidate'
                            else {'status': 'checked'})
                reply = json.loads(result.stdout or result.stderr)
                assert reply['status'] == expected['status'], receipt
                if expected['status'] == 'rejected':
                    assert result.returncode == 2, receipt
                    assert reply['diagnostic']['code'] == expected['code'], receipt
                else:
                    assert result.returncode == 0, receipt
                    assert reply['profile'] == case['profile'], receipt
                    assert reply['core_admission'] == 'not-run', receipt
        report['status'] = 'passed-current-admission-only'
    except Exception:
        report['status'] = 'failed'
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n')
    print(f"Passed {len(report['receipts'])} current Source checks; candidate remains unimplemented.")


if __name__ == '__main__':
    main()
