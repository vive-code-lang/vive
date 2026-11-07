"""Bounded real-tool Count x Bytes receiver with explicit build correspondence."""
import argparse
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
from types import SimpleNamespace

ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
CORE = ROOT/'core'
HERE = ROOT/'surface/tests/count-iteration/bytes'
BASE = ROOT/'surface/authoring/bytes/record-filter'
HELPER = BASE/'qualify.py'
RETIRE = ROOT/'surface/tests/resources/count-iteration/runtime.py'
REFERENCE = ROOT/'surface/tests/libraries/borrowed-bytes/syntax/PositionReference.lean'
REVIEW = HERE/'core-review.json'
FIXTURE = 'f2d8dde47'
BUILD_APPROVAL = 'e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
BUILD_PATH = 'surface/tests/context/focused-edits/facts/ordinary-build-approval.json'


def need(value, message):
    if not value:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, timeout=60)


def load_source(path, pin):
    raw = git('show', pin+':'+path.relative_to(ROOT).as_posix())
    need(path.resolve() == path and path.read_bytes() == raw, 'Git helper differs: '+str(path))
    namespace = {'__name__': '_count_bytes_'+path.stem, '__file__': str(path)}
    exec(compile(raw, str(path), 'exec'), namespace)
    return SimpleNamespace(**namespace)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--core-review-git', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--build-report', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--edited-source', type=Path)
    parser.add_argument('--edited-provider', type=Path)
    args = parser.parse_args()
    edited = args.edited_source is not None
    need(edited == (args.edited_provider is not None), 'edited source/provider must be supplied together')
    for pin in (args.source_revision, args.core_review_git):
        need(re.fullmatch('[0-9a-f]{40}', pin) is not None, 'supply full immutable Git revision')
    pin = args.source_revision
    args.lake, args.build_report = args.lake.absolute(), args.build_report.absolute()
    out = args.artifacts.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT/'.local') and not out.exists(), 'fresh canonical task output required')
    out.mkdir(mode=0o700)
    report = dict(schema='count-bytes-runtime/1', status='running', source_revision=pin,
                  commands=[], inputs=[], tools=[], emissions=[], treatments=[], reference=[],
                  native=[], cleanup=[], frozen_inputs=[], first_failure=None, model_requests=0,
                  host_observations=0, runtime_status='pending',
                  limits='Reused20 record histories plus7 manual U histories; Source only, no old Core replay. Requested routes coalesce only by exact product bytes after separate admission/snapshots. No host-misuse, observed leaf-trace, static Core parity, token/performance or native-proof claim.')
    protected, tools, completed, owned = {}, {}, [], []
    report['cohort'] = 'edited-U02' if edited else 'full'
    if edited:
        report['limits'] = 'One actual edited-path reused U02 history; both requested routes freshly admitted before exact-byte coalescing. No full cohort, new holdout, host-misuse, static parity or performance claim.'
    h = rt = None

    def save():
        temp = out/'report.next.json'
        temp.write_text(json.dumps(report, indent=2, allow_nan=False)+'\n')
        temp.replace(out/'report.json')

    def protect(path):
        need(path.resolve() == path and stat.S_ISREG(path.lstat().st_mode), 'redirected protected file')
        row = h.snap(path)
        protected[path] = row
        report['inputs'].append(row)
        return row

    def fixed(path, revision):
        raw = git('show', revision+':'+path.relative_to(ROOT).as_posix())
        need(path.read_bytes() == raw, 'frozen input differs: '+str(path))
        protect(path)
        report['frozen_inputs'].append(dict(path=path.relative_to(ROOT).as_posix(),
                                            revision=revision, blob=h.blob(raw)))
        return raw

    def stage(path, raw):
        h.write(path, raw)
        protect(path)
        return path

    def guard(binary=None):
        mode = 'normal' if binary is None else 'no'
        need(git('rev-parse', 'HEAD').decode().strip() == pin and
             git('status', '--porcelain', '--untracked-files='+mode) == b'', 'source/HEAD changed')
        if binary is not None:
            rows = [row for row in completed if row['path'] == str(binary)]
            s = binary.lstat()
            need(len(rows) == 1 and binary.resolve() == binary and binary.is_relative_to(out) and
                 stat.S_ISREG(s.st_mode) and s.st_uid == os.getuid() and s.st_nlink == 1 and
                 os.access(binary, os.X_OK) and h.snap(binary) == rows[0], 'owned native ELF changed')
        for path, row in protected.items():
            need(h.snap(path) == row, 'protected input changed: '+str(path))
        for path, row in tools.items():
            need(h.identity(path) == row, 'actual tool changed: '+str(path))

    env = dict(PATH=str(args.lake.parent)+':/usr/sbin:/usr/bin:/bin', HOME=os.environ['HOME'],
               PYTHONDONTWRITEBYTECODE='1', ASAN_OPTIONS='detect_leaks=1',
               UBSAN_OPTIONS='halt_on_error=1', LC_ALL='C.UTF-8', TZ='UTC')
    report.update(child_environment=env, source_guard_policy=dict(
        tracked_clean='before/after every actor',
        untracked_discovery='initial/final and every non-native actor; sampled, not continuous',
        native='exact completed pure observer ELF plus HEAD/tracked status/protected inputs/tools'))

    def run(label, argv, cwd=ROOT, binary=None):
        if binary is not None:
            need(str(argv[0]) == str(binary) and argv[1] == 'observe' and cwd == ROOT,
                 'invalid native-only actor')
        guard(binary)
        directory = out/'streams'/label
        directory.mkdir(parents=True)
        row = dict(label=label, argv=list(map(str, argv)), cwd=str(cwd), outcome='attempted',
                   guard_kind='full-source' if binary is None else 'tracked-source-native-elf')
        report['commands'].append(row)
        save()
        process = None
        try:
            with (directory/'stdout.bin').open('xb') as stdout, (directory/'stderr.bin').open('xb') as stderr:
                process = subprocess.Popen(row['argv'], cwd=cwd, env=env, stdout=stdout,
                                           stderr=stderr, start_new_session=True)
                row['pid'] = process.pid
                save()
                try:
                    code = process.wait(timeout=180)
                except BaseException as error:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        row['termination_failure'] = 'process group unsettled; retain outputs'
                    row.update(outcome='timeout' if isinstance(error, subprocess.TimeoutExpired) else 'interrupted',
                               returncode=process.returncode)
                    raise
                row.update(outcome='completed', returncode=code)
        except BaseException:
            if process is None:
                row['outcome'] = 'spawn-failed'
            raise
        finally:
            for name in ('stdout', 'stderr'):
                path = directory/(name+'.bin')
                if path.exists():
                    row[name] = h.snap(path)
            save()
        raw, err = (directory/'stdout.bin').read_bytes(), (directory/'stderr.bin').read_bytes()
        guard(binary)
        need(code == 0 and err == b'', label+' failed: '+err.decode(errors='replace')[-1500:])
        return raw

    def snapshot(label, program, provider, words=None, scalars=0, helpers=0):
        raw = run(label+'-snapshot', [CORE/'.lake/build/bin/declarations', '--snapshot', program])
        # The edited provider belongs to the caller's guarded workspace.
        # Keep qualification diagnostics in our owned results directory.
        directory = out/'provider-snapshots' if edited and program == provider else program.parent
        stage(directory/(label+'-snapshot.json'), raw)
        actual = rt.decode(raw)
        if words is None:
            h.check_snapshot(actual, program, provider, 'provider', 'run')
            return
        form, proc = h.formal, h.proc
        expected = [proc('surface_export', [form('v'+str(words), 'bytes'),
                    *[form('v'+str(words+1+i), 'word') for i in range(scalars)],
                    *[form('v'+str(i), 'word', False, False) for i in range(words)]])]
        expected += [proc('surface_fn_'+str(i), [form('v2', 'bytes'), form('v0', 'word'),
                                               form('v1', 'word')]) for i in range(1, helpers+1)]
        expected += [proc(name, [form('input', 'bytes'), form('value', 'word', False, False)])
                     for name in ('read_first', 'read_size')]
        rt.same(actual, dict(version=1, entry=str(program), sources=[
            [str(program), program.read_text()], [str(provider), provider.read_text()]],
            interface=dict(procedures=expected, nominals=[])), 'complete typed Source snapshot differs')

    def observe(label, program, entry, provider, rows, scalars, words, fault_site):
        report['runtime_status'] = 'running'
        tape = stage(program.parent/(label+'-inputs.json'), (json.dumps([
            dict(id=row['id'], bytes=list(bytes.fromhex(row['hex'])), inputs=row['inputs'],
                 ok=row['expected']['ok'], words=row['expected']['words']) for row in rows])+'\n').encode())
        actual = rt.decode(run(label+'-Reference', [args.lake, 'env', 'lean', '--run',
                                                  REFERENCE, program, entry, tape], CORE))
        sites = actual['fault_sites']
        need(len(sites) == (1 if fault_site else 0), 'unexpected provider Fault inventory')
        if sites:
            need(set(sites[0]) == {'source_procedure', 'procedure', 'location'} and
                 sites[0]['source_procedure'] == fault_site['source_procedure'] and
                 sites[0]['location'] == str(provider)+':'+str(fault_site['line']) and
                 type(sites[0]['procedure']) is str and bool(sites[0]['procedure']), 'wrong Fault source anchor')
        expected = []
        for row in rows:
            fault = row['expected']['fault']
            if fault:
                rt.same(fault, fault_site, 'Fault oracle differs from provider')
            message = sites[0]['location']+": fault in procedure '"+sites[0]['procedure']+"'" if fault else None
            expected.append(dict(id=row['id'], ok=row['expected']['ok'], words=row['expected']['words'],
                                 fault=message, unchanged_memory=True, allocations=0))
        rt.same(actual, dict(cases=len(rows), fault_sites=sites, observations=expected), 'Reference mismatch')
        report['reference'].append(dict(label=label, actual=actual))
        symbol = {0: 'vive_record_leaf', 1: 'vive_record_run', 2: 'vive_record_probe'}[scalars]
        raw = run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export', program, entry, symbol])
        signatures = list(re.finditer(rb'(?m)^bool '+symbol.encode()+rb'\(([^\n]*)\) \{\n', raw))
        shapes = [rb'const uint8_t \*\w+', rb'size_t \w+']+[rb'uint64_t \w+']*scalars+[rb'uint64_t \*\w+']*words
        need(len(signatures) == 1, 'missing unique C export')
        parts = [part.strip() for part in signatures[0].group(1).split(b',')]
        need(len(parts) == len(shapes) and all(re.fullmatch(shape, part) for shape, part in zip(shapes, parts)), 'wrong typed C export')
        c = stage(program.parent/(label+'.c'), b'#define _GNU_SOURCE\n'+raw+
                  ('\n#include "'+str(BASE/'observer.c')+'"\n').encode())
        for mode, flags in h.MODES.items():
            binary = program.parent/(label+'-'+mode+'.bin')
            need(not binary.exists(), 'owned output already exists')
            owned.append(binary)
            report.setdefault('owned_outputs', []).append(str(binary))
            save()
            run(label+'-'+mode+'-build', [Path('/usr/sbin/clang').resolve(), '-std=c11', *flags,
                '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types',
                '-DRECORD_SCALARS='+str(scalars), '-DRECORD_OUTPUTS='+str(words),
                '-I', CORE/'runtime', c, '-o', binary])
            need(binary.read_bytes().startswith(b'\x7fELF'), 'completed output is not ELF')
            completed.append(h.snap(binary))
            report['built_outputs'] = completed
            save()
            for placement in ('left', 'right'):
                for row in rows:
                    answer = rt.decode(run(label+'-'+mode+'-'+placement+'-'+row['id'],
                        [binary, 'observe', row['hex'], *row['inputs'], placement], binary=binary))
                    rt.same(answer, dict(ok=row['expected']['ok'], words=row['expected']['words'], trace=[]), 'native mismatch')
                    report['native'].append(dict(label=label, mode=mode, placement=placement,
                                                 id=row['id'], actual=answer))
                    save()

    def retire():
        need(not any(row.get('termination_failure') for row in report['commands']), 'unsettled actor; retain owned outputs')
        known = {row['path']: row for row in completed}
        for path in owned:
            if not path.exists():
                need(str(path) not in known, 'completed ELF disappeared')
                report['cleanup'].append(dict(path=str(path), never_completed=True, absent=True))
                continue
            row = h.snap(path)
            s = path.lstat()
            need(path.resolve() == path and path.is_relative_to(out) and stat.S_ISREG(s.st_mode) and
                 s.st_uid == os.getuid() and s.st_nlink == 1 and
                 (str(path) not in known or row == known[str(path)]), 'unsafe retirement')
            inspections = []
            users = rt.active_consumers(path, inspections)
            need(not users and h.snap(path) == row, 'output active/changed during retirement')
            allocated = s.st_blocks*512
            path.unlink()
            report['cleanup'].append(dict(path=str(path), snapshot=row, completed=str(path) in known,
                inspections=inspections, consumers=users, allocated_bytes=allocated, absent=not path.exists()))
            save()

    save()
    try:
        need(git('rev-parse', 'HEAD').decode().strip() == pin, 'producing HEAD differs')
        h, rt = load_source(HELPER, pin), load_source(RETIRE, pin)
        for path in (Path(__file__).resolve(), HELPER, RETIRE, REFERENCE, BASE/'observer.c'):
            fixed(path, pin)
        guard()
        fixtures = git('rev-parse', FIXTURE).decode().strip()
        packet = rt.decode(fixed(HERE/'cases.json', fixtures))
        oracle_pin = git('rev-parse', h.FREEZE).decode().strip()
        report['oracle_revision'] = oracle_pin
        original = rt.decode(fixed(BASE/'cases.json', oracle_pin))
        extra = rt.decode(fixed(BASE/'alternatives/guards.json', fixtures))
        need([row['id'] for row in packet['use_programs']] == ['U01','U02','U03','U04'] and
             sum(len(row['observations']) for row in packet['use_programs']) == 7, 'wrong U cohort')
        need(len(original['cases']) == 16 and [row['id'] for row in extra['cases']] == ['AG01','AG02','AG03','AG04'], 'wrong record cohort')
        rt.same(extra['original_packet'], dict(revision='369ba76b7', path='surface/authoring/bytes/record-filter/cases.json', preserve_original_16=True), 'additive origin differs')
        rt.same(extra['domain_basis'], {name: original['domains'][name] for name in ('Count','Pos','Byte','Total')}, 'additive domains differ')
        need(set(original['providers']) & set(extra['providers']) == {'values'}, 'additive provider collision')
        rt.same(original['providers']['values']['source'], extra['providers']['values']['source'], 'values provider differs')
        providers = dict(original['providers'])
        providers.update({key: value for key, value in extra['providers'].items() if key != 'values'})
        records = original['cases']+extra['cases']
        need(len({row['id'] for row in records}) == 20, 'duplicate record IDs')
        report['fixture_revision'] = fixtures
        approval = rt.decode(git('show', BUILD_APPROVAL+':'+BUILD_PATH))['build']
        build_raw = args.build_report.read_bytes()
        need(h.blob(build_raw) == approval['report_blob'], 'actual build report blob differs')
        # Only this byte-approved historical report permits elapsed-time floats.
        # All cases, observations, APIs, metadata and reviews use strict decode.
        build = json.loads(build_raw)
        need(build['status'] == 'passed' and
             (build['revision'], build['core_tree']) == (approval['revision'], approval['core_tree']) and
             build['tool_artifacts'] == approval['tool_artifacts'], 'actual build receipt differs')
        protect(args.build_report)
        changed = git('diff', '--name-only', '--no-renames', approval['revision'], pin, '--', 'core').decode().splitlines()
        need(changed == ['core/spec/SPEC.html', 'core/spec/SPEC.md'], 'Core delta is not exactly two SPEC documents')
        review = rt.decode(fixed(REVIEW, args.core_review_git))
        correspondence = dict(schema='count-bytes-core-docs-review/1', build_approval_git=BUILD_APPROVAL,
            build_revision=approval['revision'], build_core_tree=approval['core_tree'],
            reviewed_core_tree=git('rev-parse', pin+':core').decode().strip(), changed_paths=[dict(
                path=path, before=git('rev-parse', approval['revision']+':'+path).decode().strip(),
                after=git('rev-parse', pin+':'+path).decode().strip()) for path in changed])
        rt.same(review['correspondence'], correspondence, 'Root docs-only review differs')
        report['build_approval'] = dict(git=BUILD_APPROVAL, path=BUILD_PATH, actual_build=approval['revision'],
                                        actual_core_tree=approval['core_tree'], review_git=args.core_review_git,
                                        review_path=REVIEW.relative_to(ROOT).as_posix(), review_blob=h.blob(REVIEW.read_bytes()),
                                        correspondence=correspondence, fresh_build=False)
        need(str(args.lake) == approval['command'][0], 'Lake differs from actual build')
        for row in approval['tool_artifacts']:
            path = Path(row['path'])
            value = h.snap(path)
            need([value['bytes'], value['blob'], value['identity'][:6]] ==
                 [row['bytes'], row['blob'], row['identity']], 'actual Core ELF differs')
            tools[path] = h.identity(path)
            report['tools'].append(value)
        need(set(tools) == {CORE/'.lake/build/bin'/name for name in ('vive','declarations','nativeC')}, 'wrong Core tool set')
        for path in (Path(sys.executable).resolve(), args.lake.resolve(), args.lake.with_name('lean').resolve(), Path('/usr/sbin/clang').resolve()):
            tools[path] = h.identity(path)
            report['tools'].append(h.snap(path))
        provider_paths = {}
        for name, profile in ([( 'values', providers['values'])] if edited else providers.items()):
            if edited:
                provider = args.edited_provider.absolute()
                need(provider.resolve() == provider and provider.is_relative_to(ROOT/'.local') and
                     stat.S_ISREG(provider.lstat().st_mode) and provider.lstat().st_uid == os.getuid() and
                     provider.lstat().st_nlink == 1 and provider.read_bytes() == profile['source'].encode(),
                     'edited provider is not exact owned values source')
                protect(provider)
            else:
                provider = stage(out/'providers'/name/'provider.vive', profile['source'].encode())
            provider_paths[name] = provider
            run('provider-'+name+'-check', [CORE/'.lake/build/bin/vive', 'check', provider])
            snapshot('provider-'+name, provider, provider)
        if not edited:
            calibration = [dict(id='leaf-255', hex='ff', inputs=[], expected=dict(
                ok=False, words=[], fault=dict(source_procedure='read_first', line=5)))]
            observe('calibration', provider_paths['fault-on-255'], 'read_first',
                    provider_paths['fault-on-255'], calibration, 0, 1, providers['fault-on-255']['fault_site'])
        prefix = [sys.executable, '-B', ROOT/'surface/vive']
        values = provider_paths['values']
        common = ['--core-library', values, '--core-query', 'compiled', '--lake', args.lake]
        api_controls = {}
        for result in (('Reply',) if edited else ('Reply', 'Field')):
            text = packet['prefix']+'pub run(view input:Bytes,n:Count)->'+result+'{return Ok(0);}\n'
            source = stage(out/'sources'/('api-'+result+'.vive'), text.encode())
            api_controls[result] = rt.decode(run('api-control-'+result, [*prefix, 'api', source, *common]))
        jobs = []
        for row in packet['use_programs']:
            if edited and row['id'] != 'U02':
                continue
            if edited:
                source = args.edited_source.absolute()
                need(source.resolve() == source and source.is_relative_to(ROOT/'.local') and
                     stat.S_ISREG(source.lstat().st_mode) and source.lstat().st_uid == os.getuid() and
                     source.lstat().st_nlink == 1 and source.read_bytes() == (packet['prefix']+row['body']).encode(),
                     'edited path is not exact owned frozen U02 bytes')
                report['edited_source'] = protect(source)
                need([observation['id'] for observation in row['observations']] == ['captured-three-skip-zero'],
                     'edited U02 must select exactly its one original history')
            else:
                source = stage(out/'sources'/(row['id']+'.vive'), (packet['prefix']+row['body']).encode())
            rows = [dict(**observation, expected={key: observation[key] for key in ('ok','words','fault')})
                    for observation in row['observations']]
            jobs.append(dict(id=row['id'], source=source, provider='values', entry='run', rows=rows,
                             words=2, scalars=1, helpers=2, api=api_controls['Field' if row['id']=='U04' else 'Reply']))
        if not edited:
            text = fixed(BASE/'program.vive', fixtures).decode()
            for edit in packet['record_client_reuse']['edits_each_exactly_once']:
                need(text.count(edit['old']) == 1, 'record loop edit must match exactly once')
                text = text.replace(edit['old'], edit['new'])
            source = stage(out/'sources/record-count.vive', text.encode())
            api = rt.decode(fixed(BASE/'source-api.json', fixtures))
            for name in providers:
                for entry in ('run', 'probe'):
                    rows = [row for row in records if (row['provider'], row['entry']) == (name, entry)]
                    if rows:
                        jobs.append(dict(id='record-'+name+'-'+entry, source=source, provider=name,
                            entry=entry, rows=rows, words=3, scalars=1 if entry=='run' else 2,
                            helpers=2 if entry=='run' else 1, api=api))
        expected_reference, expected_binaries = (0, 0) if edited else (1, 3)
        for job in jobs:
            label, provider = job['id'], provider_paths[job['provider']]
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
            checked = rt.decode(run(label+'-Source-check', [*prefix, 'check', job['source'], *common]))
            need(checked['status'] == 'checked' and checked['profile'] == 'scalar-0-readonly-bytes' and
                 checked['core_admission'] == 'not-run', 'unexpected normal Source check')
            rt.same(rt.decode(run(label+'-api', [*prefix, 'api', job['source'], *common])), job['api'], 'full Source API differs')
            products = []
            for style in ('inline', 'shared'):
                program, mapping = out/'products'/label/(style+'.vive'), out/'products'/label/(style+'.map.json')
                program.parent.mkdir(parents=True, exist_ok=True)
                run(label+'-'+style+'-emit', [*prefix, 'emit-core-export', job['source'], '--entry', job['entry'],
                    '--calls', style, '--output', program, '--map', mapping, *common])
                protect(program); protect(mapping)
                run(label+'-'+style+'-Core-check', [CORE/'.lake/build/bin/vive', 'check', program])
                snapshot(label+'-'+style, program, provider, job['words'], job['scalars'], job['helpers'])
                report['emissions'].append(dict(unit=label, requested=style, product=h.snap(program), mapping=h.snap(mapping)))
                products.append((style, program))
            equal = products[0][1].read_bytes() == products[1][1].read_bytes()
            selected = products[:1] if equal else products
            report['treatments'].append(dict(unit=label, requested=['inline','shared'], byte_equal=equal,
                executed=[style for style, _ in selected], cases=[row['id'] for row in job['rows']]))
            for style, program in selected:
                expected_reference += len(job['rows']); expected_binaries += 3
                observe(label+'-'+style, program, 'surface_export', provider, job['rows'], job['scalars'],
                        job['words'], providers[job['provider']].get('fault_site'))
        units = 1 if edited else 12
        need(len(jobs) == len(report['treatments']) == units and len(report['emissions']) == units*2, 'incomplete Source unit set')
        report['expected'] = dict(reference=expected_reference, native=expected_reference*6, binaries=expected_binaries)
        need(sum(row['actual']['cases'] for row in report['reference']) == expected_reference and
             len(report['native']) == expected_reference*6 and len(completed) == expected_binaries, 'incomplete runtime cohort')
        guard()
        report['final_tools'] = [h.snap(Path(row['path'])) for row in report['tools']]
        rt.same(report['final_tools'], report['tools'], 'final tool bytes differ')
        report['behavior_status'] = 'passed'
    except BaseException as error:
        report.update(status='failed-count-bytes-runtime', first_failure=dict(type=type(error).__name__, message=str(error)))
        report['runtime_status'] = 'failed' if report['runtime_status'] == 'running' else 'not-run'
        save()
        raise
    finally:
        active_failure = sys.exc_info()[0] is not None
        try:
            if h is not None and rt is not None:
                retire()
            report['cleanup_complete'] = True
            if not active_failure:
                need(len(report['cleanup']) == len(completed) and
                     all(row.get('completed') and row['absent'] for row in report['cleanup']), 'incomplete cleanup')
        except BaseException as error:
            report['cleanup_failure'] = dict(type=type(error).__name__, message=str(error))
            if not active_failure:
                report.update(status='failed-count-bytes-cleanup', first_failure=report['cleanup_failure'])
                report['runtime_status'] = 'failed'
                raise
        finally:
            save()
    report.update(status='passed-count-bytes-edited-U02' if edited else 'passed-count-bytes-source-runtime', runtime_status='passed',
                  retired_allocated_bytes=sum(row.get('allocated_bytes', 0) for row in report['cleanup']))
    save()
    print(report['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
