"""Post-model private-type adapter refusal and byte-preservation controls."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    args = parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),
            'fresh absolute /tmp output required')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], controls=[])
    code = 1

    def git(*cmd):
        return subprocess.check_output(['git', *cmd], cwd=ROOT, text=True).strip()

    def save():
        (out/'summary.json').write_text(json.dumps(report, indent=2)+'\n')

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute pinned Lake required')
        files = [HERE/name for name in ('adapter-check.py', 'ADAPTER-CASES.json',
                 'Infer.lean', 'explicit.vive', 'type-holes.vive')]
        blobs = {}
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            original = subprocess.check_output(['git', 'show', revision+':'+relative], cwd=ROOT)
            require(path.read_bytes() == original, 'selected Git input changed: '+relative)
            blobs[relative] = git('rev-parse', revision+':'+relative)
        tools = [args.lake, args.lake.parent/'lean', ROOT/'core/.lake/build/bin/vive']
        stamps = {p:(p.stat().st_size, p.stat().st_mtime_ns) for p in [*files, *tools]}
        report.update(revision=revision, input_blobs=blobs,
                      scope='Eight post-model adapter controls; no independent runtime histories or production parser changes.')

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(all((p.stat().st_size, p.stat().st_mtime_ns) == s for p,s in stamps.items()),
                    'selected input/tool changed')

        def run(label, cmd, expected):
            guard()
            try:
                result = subprocess.run(list(map(str, cmd)), cwd=ROOT/'core',
                                        text=True, capture_output=True, timeout=120)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value, bytes) else value or ''
                report['commands'].append(dict(label=label, command=list(map(str, cmd)),
                    exit=None, expected=expected, status='timeout',
                    stdout=decoded(error.stdout), stderr=decoded(error.stderr)))
                save()
                raise
            record = dict(label=label, command=list(map(str, cmd)), exit=result.returncode,
                          expected=expected, stdout=result.stdout, stderr=result.stderr)
            report['commands'].append(record)
            save()
            require(result.returncode == expected, label+': wrong actual exit')
            guard()
            return result

        base = (HERE/'type-holes.vive').read_text()
        explicit = (HERE/'explicit.vive').read_text()
        packet = json.loads((HERE/'ADAPTER-CASES.json').read_text())
        require(len(packet['rows']) == 8, 'frozen control count differs')
        for row in packet['rows']:
            kind = row.get('kind')
            source = explicit if kind == 'explicit' else base
            if kind in ('helper-only', 'nonword-caller'):
                source = base.split('\nproc ', 1)[0]+'\n'
            if kind in ('conflicting-call', 'nonword-caller'):
                source += '\n'+packet['owner_caller']
            if 'old' in row:
                require(source.count(row['old']) >= 1, 'missing frozen replacement')
                source = source.replace(row['old'], row['new'], 1)
            work = out/row['id']
            work.mkdir()
            input_path, product = work/'input.vive', work/'product.vive'
            input_path.write_text(source)
            if kind == 'existing-output':
                product.write_bytes(b'retained output\n')
            before = product.read_bytes() if product.exists() else None
            result = run(row['id'], [args.lake, 'env', 'lean', '--run', HERE/'Infer.lean',
                                     input_path, product], row['exit'])
            if row['exit']:
                require(row['diagnostic'] in result.stderr, 'missing declared adapter refusal')
                require((product.read_bytes() if product.exists() else None) == before,
                        'refused adapter published or changed a product')
            else:
                summary = json.loads(result.stdout)
                require(summary['status'] == 'solved', 'adapter did not solve')
                expected = explicit.replace('edit words:word', 'words:word', 1) if 'Core_exit' in row else explicit
                require(product.read_bytes() == expected.encode(), 'body/mode/exit bytes changed')
                if 'Core_exit' in row:
                    checked = run(row['id']+'-Core', [tools[-1], 'check', product], row['Core_exit'])
                    require(row['Core_diagnostic'] in checked.stderr, 'readonly-mode refusal changed')
            report['controls'].append(dict(id=row['id'], status='passed', adapter_exit=result.returncode))
            save()
        guard()
        report['status'] = 'passed'
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    report['actual_exit'] = code
    save()
    print(json.dumps({k:report.get(k) for k in ('status','failure','actual_exit')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
