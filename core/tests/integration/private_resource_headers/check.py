"""Check source admission and declaration privacy; never build or execute workers."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / '.lake/build/bin'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    require(not args.report.exists(), 'report already exists')
    expected = json.loads((HERE / 'EXPECTED.json').read_text())
    report = {'commands': [], 'tools': {name: hashlib.sha256((BIN / name).read_bytes()).hexdigest()
                                       for name in ('vive', 'declarations')},
              'build_provenance': 'prebuilt tools; this test does not attest producing source',
              'scope': 'Core check/declaration projection only; no runtime or native execution'}

    def run(argv, exit_code=0, error=None):
        process = subprocess.run([str(x) for x in argv], capture_output=True, text=True)
        report['commands'].append({'argv': [str(x) for x in argv], 'exit': process.returncode,
                                   'stdout': process.stdout, 'stderr': process.stderr})
        require(process.returncode == exit_code, f'unexpected exit for {argv}: {process.returncode}')
        if error is not None:
            require(error in process.stderr, f'missing privacy refusal: {process.stderr}')
        return process.stdout

    try:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = (HERE / 'provider.vive').read_text()
            # Ordinary public resource syntax is an independent unchanged control.
            public = root / 'public.vive'
            public.write_text(source.replace('private resource Hidden', 'resource Hidden', 1))
            run([BIN / 'vive', 'check', public])
            run([BIN / 'vive', 'check', HERE / 'provider.vive'], expected['provider_check_exit'])
            run([BIN / 'vive', 'check', HERE / 'client.vive'], expected['client_check_exit'])
            for within, key in [(False, 'public_projection'), (True, 'within_projection')]:
                argv = [BIN / 'declarations', *(['--within'] if within else []), HERE / 'provider.vive']
                declarations = json.loads(run(argv))
                nominals = {row['name']: row for row in declarations['nominals']}
                for name, fields in expected[key].items():
                    for field, value in fields.items():
                        require(nominals[name][field] == value, f'{key} {name}.{field}: {nominals[name][field]}')
            shutil.copyfile(HERE / 'provider.vive', root / 'provider.vive')
            bad = root / 'client.vive'
            bodies = {
                'imported_pack': 'proc bad in value:word result?:Hidden ok result err value\n  pack result value\n  return ok\nend\n',
                'imported_unpack': 'proc bad in value:Hidden result?:word ok result err value\n  unpack value result\n  return ok\nend\n'}
            for kind, body in bodies.items():
                bad.write_text('import provider.vive\n' + body)
                run([BIN / 'vive', 'check', bad], expected[kind]['exit'], expected[kind]['stderr_contains'])
        report['status'] = 'passed'
        exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
        exit_code = 1
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(report['status'] + ': private resource headers, same-module transfer and imported privacy')
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
