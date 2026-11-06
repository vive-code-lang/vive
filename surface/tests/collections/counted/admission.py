#!/usr/bin/env python3
"""Real-provider R3 admission/refusal and deliberate representation migrations."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import types

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
FREEZE = '07353f6a435d7b3b212a5e0edba45b09fb505722'


def require(value, message):
    if not value:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def source(row, packet):
    if 'full_source' in row:
        return row['full_source']
    text = git('show', FREEZE + ':surface/tests/collections/counted/candidate.vive').decode()
    for edit in row.get('edits', []):
        require(text.count(edit['old']) == 1, 'ambiguous frozen edit')
        text = text.replace(edit['old'], edit['new'], 1)
    return text + row.get('append_function', '')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision', 'core-tools-built-from', 'lake'):
        parser.add_argument('--' + name, required=True)
    for name in ('out', 'build-report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.out.absolute()
    require(out.resolve() == out and not out.exists(), 'use a fresh canonical output')
    out.mkdir(mode=0o700)
    data = dict(status='running', source_revision=args.source_revision,
                core_tools_built_from=args.core_tools_built_from, freeze=FREEZE,
                commands=[], migrations=[], refusals=[], first_failure=None,
                runtime_attempted=False)
    watched = {}

    def save():
        temp = out / 'report.tmp'
        temp.write_text(json.dumps(data, indent=2) + '\n')
        temp.replace(out / 'report.json')

    def guard():
        require(git('rev-parse', 'HEAD').decode().strip() == args.source_revision, 'HEAD changed')
        require(not git('status', '--porcelain'), 'dirty producing tree')
        for path, raw in watched.items():
            require(path.is_file() and path.read_bytes() == raw, 'bound input changed')

    def bind(revision, relative):
        raw = git('show', revision + ':' + relative)
        path = out / 'inputs' / revision / relative
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        require(path.read_bytes() == raw, 'retained input differs')
        watched[path] = raw
        return raw

    save()
    try:
        guard()
        receipt = args.build_report.resolve(strict=True)
        raw = receipt.read_bytes(); watched[receipt] = raw
        (out / 'build.json').write_bytes(raw)
        build = json.loads(raw)
        tree = git('rev-parse', args.source_revision + ':core').decode().strip()
        require(build['status'] == 'passed' and build['exit_code'] == 0 and
                build['revision'] == args.core_tools_built_from and
                build['core_tree'] == tree == git('rev-parse', args.core_tools_built_from + ':core').decode().strip(),
                'incoherent Core build receipt')
        tools = [ROOT / 'core/.lake/build/bin/declarations', ROOT / 'core/.lake/build/bin/vive']
        before = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in tools}
        data['tool_sha256'] = before
        helper = 'surface/tests/cross_layer/processes.py'
        process = types.ModuleType('_count_instance_admission_process')
        exec(compile(bind(args.source_revision, helper), str(ROOT / helper), 'exec',
                     dont_inherit=True, optimize=sys.flags.optimize), process.__dict__)
        bind(args.source_revision, 'surface/tests/collections/counted/admission.py')
        packet = json.loads(bind(FREEZE, 'surface/tests/collections/counted/cases.json'))
        env = {**os.environ, 'PATH': str(Path(args.lake).absolute().parent) + os.pathsep + os.environ['PATH'],
               'LC_ALL': 'C', 'TZ': 'UTC', 'PYTHONDONTWRITEBYTECODE': '1'}

        def run(label, argv, code=0):
            guard()
            row = dict(id=label, argv=list(map(str, argv)), expected_exit=code, state='attempted')
            data['commands'].append(row); save()
            try:
                p = process.run_process(row['argv'], cwd=ROOT, timeout=300, env=env)
            except BaseException as error:
                row.update(state=type(error).__name__, stdout=getattr(error, 'stdout', '') or '',
                           stderr=getattr(error, 'stderr', '') or '')
                save(); raise
            row.update(state='completed', exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            save(); guard()
            require(p.returncode == code, label + ': wrong exit')
            if code == 0:
                require(not p.stderr, label + ': unexpected diagnostics')
            return p

        def provider(relative):
            path = ROOT / relative
            result = json.loads(run('snapshot-' + str(len(data['commands'])),
                [tools[0], '--snapshot', path]).stdout)
            require(result['entry'] == str(path.resolve()) and result['version'] == 1 and
                    result['sources'] and isinstance(result['interface'], dict), 'incomplete snapshot')
            for name, text in result['sources']:
                member = Path(name)
                require(member.resolve() == member and member.is_relative_to(ROOT), 'unexpected provider member')
                require(member.read_bytes() == bind(args.source_revision, member.relative_to(ROOT).as_posix()) == text.encode(),
                        'provider differs from producing Git')
                watched[member] = text.encode()
            return path

        vector = provider('core/std/owned_vector.vive')
        libraries = {str(vector): vector}
        for row in packet['R3_migrations']['cases'] + packet['refused']:
            relative = row.get('actual_provider', row.get('provider'))
            if relative and str(ROOT / relative) not in libraries:
                libraries[str(ROOT / relative)] = provider(relative)

        def flags(path):
            return ['--core-library', path, '--lake', args.lake, '--core-query', 'compiled']

        public = [sys.executable, '-I', '-S', '-B', '-X', 'pycache_prefix=' + str(out / 'unused-pyc'), *(['-O'] if sys.flags.optimize else []), ROOT / 'surface/vive']
        representations = 'surface/tests/resources/count-iteration/representations/'
        for row in packet['R3_migrations']['cases']:
            library = ROOT / row['actual_provider']
            candidate_path = ROOT / representations / row['candidate']
            control_path = ROOT / representations / row['while_control']
            for path in (candidate_path, control_path):
                require(path.read_bytes() == bind(args.source_revision, path.relative_to(ROOT).as_posix()), 'migration source changed')
            before_api = json.loads(run(row['id'] + '-while', [*public, 'api', control_path, *flags(library)]).stdout)
            after_api = json.loads(run(row['id'] + '-count', [*public, 'api', candidate_path, *flags(library)]).stdout)
            require(before_api == after_api, 'migration changed public API')
            data['migrations'].append(dict(id=row['id'], status='checked', API_equal=True))
        for row in packet['refused']:
            directory = out / row['id']; directory.mkdir()
            path = directory / 'source.vive'; path.write_text(source(row, packet)); watched[path] = path.read_bytes()
            product, source_map = directory / 'output.vive', directory / 'map.json'
            product.write_bytes(b'prior-Core-product\n'); source_map.write_bytes(b'prior-map-product\n')
            p = run(row['id'], [*public, 'emit-core-export', path, '--entry', 'run',
                '--output', product, '--map', source_map, *flags(ROOT / row.get('provider', 'core/std/owned_vector.vive'))], 2)
            require(not p.stdout and json.loads(p.stderr)['diagnostic']['code'] == row['expected_code'], 'wrong refusal')
            require(product.read_bytes() == b'prior-Core-product\n' and source_map.read_bytes() == b'prior-map-product\n', 'refusal published output/map')
            data['refusals'].append(dict(id=row['id'], code=row['expected_code'], products_unchanged=True))
        row = packet['admission_controls'][0]
        seed = next(c for c in packet['refused'] if c['id'] == row['source_from'])
        text = source(seed, packet); old, new = row['replace_once']
        require(text.count(old) == 1, 'ambiguous positive neighbor')
        path = out / 'fully-explicit-reader.vive'; path.write_text(text.replace(old, new, 1)); watched[path] = path.read_bytes()
        run(row['id'], [*public, 'check', path, *flags(ROOT / seed['provider'])])
        guard()
        require(before == {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in tools}, 'Core query tools changed')
        data.update(status='passed-R3-real-provider-admission', limits='Source/provider/API/output-preservation only; no Reference/native, token or performance claim.')
    except BaseException as error:
        data.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error)))
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
