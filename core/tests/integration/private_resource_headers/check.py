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
    adoption = json.loads((HERE / 'ADOPTION.json').read_text())
    for name, digest in adoption['original_sha256'].items():
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest,
                'historical fixture changed: ' + name)
    report = {'commands': [], 'tools': {name: hashlib.sha256((BIN / name).read_bytes()).hexdigest()
                                       for name in ('vive', 'declarations')},
              'adoption': adoption,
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
            original = adoption['original_client']
            run([BIN / 'vive', 'check', HERE / 'client.vive'], original['exit'], original['stderr_contains'])
            opaque = adoption['opaque_client']
            run([BIN / 'vive', 'check', HERE / opaque['source']], opaque['exit'])
            for within, key in [(False, 'public_projection'), (True, 'within_projection')]:
                argv = [BIN / 'declarations', *(['--within'] if within else []), HERE / 'provider.vive']
                declarations = json.loads(run(argv))
                nominals = {row['name']: row for row in declarations['nominals']}
                for name, fields in adoption[key].items():
                    for field, value in fields.items():
                        require(nominals[name][field] == value, f'{key} {name}.{field}: {nominals[name][field]}')
            shutil.copyfile(HERE / 'provider.vive', root / 'provider.vive')
            bad = root / 'client.vive'
            opening = adoption['imported_openings']
            for resource in opening['resources']:
                for operation in opening['operations']:
                    if operation == 'pack':
                        body = f'proc bad in value:word result?:{resource} ok result err value\n  pack result value\n'
                    else:
                        body = f'proc bad in value:{resource} result?:word ok result err value\n  unpack value result\n'
                    bad.write_text('import provider.vive\n' + body + '  return ok\nend\n')
                    run([BIN / 'vive', 'check', bad], opening['exit'], opening['stderr_contains'])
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
