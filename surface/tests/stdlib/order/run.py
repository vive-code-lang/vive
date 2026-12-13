"""Replay the fourteen literal ordering cases with typed inputs and C output slots."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools.native_frontend import Diagnostic, request


def reference(row):
    def scalar(n):
        return str(n) if abs(n) >= 2**53 else n

    try:
        response = request('run', path=HERE/'client.vive', entry=row['entry'],
                           inputs=[scalar(n) for n in row['inputs']])
    except Diagnostic as error:
        if row['id'] != 'raw-input-refusal' or error.code != 'S_INPUT':
            raise
        return dict(id=row['id'], rejected=error.code)
    actual = response['observation']
    expected = dict(status='ok', result=scalar(row['words'][0])) if row['outer'] else dict(status='err', result=None)
    if actual != expected:
        raise ValueError((row['id'], actual, expected))
    return dict(id=row['id'], **actual)


def native(work, rows, cc):
    names = list(dict.fromkeys(r['entry'] for r in rows))
    exports = '[exports]\n' + ''.join(f'{n} = "vive_{n}"\n' for n in names)
    tape = work/'inputs.txt'
    tape.write_text(''.join(f"{i} {names.index(r['entry'])} {r['inputs'][0]} {r['inputs'][1]}\n"
                            for i, r in enumerate(rows)))
    calls = '\n'.join(f'case {i}: ok = vive_{n}(a, b, &out.value); break;' for i, n in enumerate(names))
    body = (HERE/'batch-body.c').read_text().replace('/* Actual header-declared calls are inserted here. */', calls)
    observer = work/'observe.c'
    observer.write_text('#include "order.h"\n' + body)

    def package(action, app, *flags):
        subprocess.run([ROOT/'vive', 'package', action, app, '--cc', cc, '--cache', work/'cache', *flags],
                       check=True, stdout=subprocess.PIPE)

    def replay(app, route):
        for profile, flag in [('dev', '-O0'), ('release', '-O2')]:
            library, header = work/'order.a', work/'order.h'
            package('build', app, '--profile', profile, '--kind', 'static', '--header', header, '-o', library)
            host = work/('observe-' + route + '-' + profile)
            subprocess.run([cc, '-std=c11', flag, observer, library, '-o', host], check=True)
            actual = subprocess.check_output([host, tape], text=True).splitlines()
            for i, (row, line) in enumerate(zip(rows, actual, strict=True)):
                result = json.loads(line)
                expected = dict(index=i, ok=row['outer'], words=row['words'], raw_words=row['words'] or [987654321])
                if result != expected:
                    raise ValueError((row['id'], result, expected))
                yield dict(id=row['id'], route=route, profile=profile, **result)

    with tempfile.TemporaryDirectory(dir=work) as directory:
        source = Path(directory)
        (source/'vive.toml').write_text('[package]\nlanguage="1"\nname="ordering"\nversion="1"\n' + exports)
        shutil.copyfile(HERE/'client.vive', source/'lib.vive')
        yield from replay(source, 'source')
        package('pack', source, '--no-summaries', '-o', work/'ordering.vpkg')
    app = work/'consumer'
    app.mkdir()
    (app/'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                 '[dependencies]\nordering={artifact="../ordering.vpkg"}\n' + exports)
    (app/'lib.vive').write_text('pub import ordering (' + ', '.join(names) + ')\n')
    yield from replay(app, 'packed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    rows = json.loads((HERE/'CASES.json').read_text())['rows']
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(revision=revision, reference=[], native=[])
    try:
        report['reference'].extend(reference(r) for r in rows)
        report['native'].extend(native(work, rows, args.cc))
        report['status'] = 'passed'
        print(f"{len(rows)} literal cases and {len(report['native'])} native observations passed.")
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        (work/'report.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
