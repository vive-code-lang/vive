"""Check the production CLI against the complete preimplementation workflow."""
import argparse
import json
from pathlib import Path
import subprocess

from retain import expand

ROOT = Path(__file__).resolve().parents[3]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--name', required=True, help='fresh local artifact basename')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    assert Path(args.name).name == args.name and args.name not in ('.', '..')
    assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT).strip()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    baseline = expand(json.loads((ROOT / 'docs/spec/results/surface-declaration-workflow.json').read_text()))
    expected = baseline['warm'][0]['interpreted']
    report = dict(status='running', revision=revision, compared_with=baseline['revision'], workflows=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    try:
        for engine in ('interpreted', 'compiled'):
            directory = ROOT / '.local/declaration-workflows' / (args.name + '-' + engine)
            directory.mkdir(parents=True, exist_ok=False)
            observations = []
            for receipt in expected['commands']:
                replacements = [('$WORKFLOWS/' + expected['label'], str(directory)),
                                ('$VIVE_ROOT', str(ROOT)), ('$LAKE', str(args.lake.absolute()))]
                def absolute(text):
                    for old, new in replacements:
                        text = text.replace(old, new)
                    return text
                argv = [str(ROOT / 'surface/vive'), *map(absolute, receipt['command'][4:])]
                if engine == 'compiled':
                    argv += ['--core-query', 'compiled']
                result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=600)
                label = receipt['label']
                (directory / (label + '.stdout')).write_text(result.stdout)
                (directory / (label + '.stderr')).write_text(result.stderr)
                def normalize(text):
                    return text.replace(str(directory), '$ARTIFACTS').replace(str(ROOT), '$VIVE_ROOT')
                row = dict(label=label, exit_code=result.returncode,
                           stdout=normalize(result.stdout), stderr=normalize(result.stderr))
                assert row == {key: receipt[key] for key in row}, label
                observations.append(row)
            for strategy, text in expected['generated'].items():
                assert (directory / (strategy + '.vive')).read_text() == text
            report['workflows'].append(dict(engine=engine, observations=observations,
                                           generated_core_equal=['inline', 'shared']))
        command = [str(ROOT / 'surface/vive'), 'api', str(ROOT / 'surface/authoring/surface/clamp.vive'),
                   '--core-query', 'compiled']
        refused = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=10)
        assert refused.returncode == 3 and not refused.stdout
        assert json.loads(refused.stderr)['message'] == '--core-query requires core-api or --core-library'
        report['unrelated_command_refused'] = True
        assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT).strip()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == revision
        report['status'] = 'passed'
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        args.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
