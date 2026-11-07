"""Normal CLI/context/edit Count x Bytes transaction and one edited reuse."""
import argparse
from contextlib import redirect_stdout, redirect_stderr
from copy import deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
CORE = ROOT/'core'
HERE = ROOT/'surface/tests/count-iteration/bytes'
CASE = HERE/'normal-tools/case.json'
PREREQUISITE = HERE/'normal-tools/prerequisite.json'
RUNTIME = HERE/'runtime.py'
FIXTURE = 'f2d8dde47'
PRIOR = '4b67137d0'


def need(value, message):
    if not value:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, timeout=60)


def exact_module(path, pin):
    raw = git('show', pin+':'+path.relative_to(ROOT).as_posix())
    need(path.resolve() == path and path.read_bytes() == raw, 'Git helper differs')
    namespace = {'__name__': '_count_bytes_normal_'+path.stem, '__file__': str(path)}
    exec(compile(raw, str(path), 'exec'), namespace)
    return namespace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision', 'case-git', 'core-review-git', 'prerequisite-git'):
        parser.add_argument('--'+name, required=True)
    for name in ('lake', 'build-report', 'runtime-root', 'artifacts'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    for pin in (args.source_revision, args.case_git, args.core_review_git, args.prerequisite_git):
        need(re.fullmatch('[0-9a-f]{40}', pin), 'full immutable Git revision required')
    pin, out = args.source_revision, args.artifacts.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT/'.local') and not out.exists(), 'fresh owned output required')
    out.mkdir(mode=0o700)
    work = out/'work'
    work.mkdir(mode=0o700)
    report = dict(schema='count-bytes-normal-tools/1', status='running', source_revision=pin,
        commands=[], frozen_inputs=[], tools=[], checks=[], mutations=[], inspections=[],
        first_failure=None, runtime_status='pending', runtime_executed=False, model_requests=0,
        limits='Ordinary Source-only context and provider-bound body editing; five refusals per engine. One actual edited-path reused U02 runtime only. No captured/public facts, new holdout, static parity or performance claim.')
    protected, tools, state = {}, {}, None
    h = rt = None

    def save():
        temp = out/'report.next.json'
        temp.write_text(json.dumps(report, indent=2, allow_nan=False)+'\n')
        temp.replace(out/'report.json')

    def bind(path, revision):
        raw = git('show', revision+':'+path.relative_to(ROOT).as_posix())
        need(path.resolve() == path and path.read_bytes() == raw, 'frozen input differs')
        protected[path] = h.snap(path)
        report['frozen_inputs'].append(dict(path=str(path), revision=revision, blob=h.blob(raw)))
        return raw

    def tree():
        rows = {}
        for path in sorted(work.rglob('*')):
            s = path.lstat()
            need(path.resolve() == path and s.st_uid == os.getuid(), 'redirected workspace')
            rows[path.relative_to(work).as_posix()] = (
                dict(directory=[s.st_dev, s.st_ino, s.st_mode, s.st_uid]) if stat.S_ISDIR(s.st_mode)
                else h.snap(path))
            need(stat.S_ISDIR(s.st_mode) or (stat.S_ISREG(s.st_mode) and s.st_nlink == 1), 'unsafe workspace file')
        return rows

    def guard():
        need(git('rev-parse', 'HEAD').decode().strip() == pin and
             git('status', '--porcelain', '--untracked-files=normal') == b'', 'source/HEAD changed')
        for path, row in protected.items():
            rt.same(h.snap(path), row, 'protected input changed')
        for path, row in tools.items():
            rt.same(h.identity(path), row, 'actual tool changed')
        if state is not None:
            rt.same(tree(), state, 'unexpected workspace change')

    def expected_revision(source, provider):
        manifest = dict(entry=str(provider), sources=[[str(provider), provider.read_text()]])
        provider_revision = h.blob(b'vive-core-provider-source-v1\0'+canonical(manifest))
        revision = h.blob(b'vive-provider-bound-edit-v1\0'+json.dumps(
            [h.blob(source.read_bytes()), provider_revision], separators=(',', ':')).encode())
        return revision, provider_revision

    env = dict(PATH=str(args.lake.absolute().parent)+':/usr/sbin:/usr/bin:/bin', HOME=os.environ['HOME'],
               PYTHONDONTWRITEBYTECODE='1', LC_ALL='C.UTF-8', TZ='UTC')
    report['child_environment'] = env

    def run(label, argv, code=0, publication=None):
        nonlocal state
        guard()
        before = deepcopy(state)
        directory = out/'streams'/label
        directory.mkdir(parents=True)
        row = dict(label=label, argv=list(map(str, argv)), cwd=str(ROOT), expected_exit=code, outcome='attempted')
        report['commands'].append(row)
        save()
        process = None
        try:
            with (directory/'stdout.bin').open('xb') as stdout, (directory/'stderr.bin').open('xb') as stderr:
                process = subprocess.Popen(row['argv'], cwd=ROOT, env=env, stdout=stdout, stderr=stderr, start_new_session=True)
                row['pid'] = process.pid
                save()
                try:
                    result = process.wait(timeout=300)
                except BaseException as error:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        row['termination_failure'] = 'process group unsettled'
                    row.update(outcome='timeout' if isinstance(error, subprocess.TimeoutExpired) else 'interrupted', returncode=process.returncode)
                    raise
                row.update(outcome='completed', returncode=result)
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
        if publication is not None:
            source, expected = publication
            after, key = tree(), source.relative_to(work).as_posix()
            rt.same({k:v for k,v in after.items() if k != key}, {k:v for k,v in before.items() if k != key}, 'edit wrote another input/product')
            need(source.read_bytes() == expected and stat.S_IMODE(source.stat().st_mode) == case['workspace']['mode'] and
                 after[key]['identity'][:2] != before[key]['identity'][:2], 'edit bytes/mode/atomic replacement differ')
            state = after
        guard()
        stdout, stderr = (directory/'stdout.bin').read_bytes(), (directory/'stderr.bin').read_bytes()
        need(result == code and (not stderr if code == 0 else not stdout), 'wrong tool exit/channel')
        need(b'Traceback (most recent call last)' not in stderr, 'traceback is not a refusal')
        report['checks'].append(dict(label=label, before=before, after=deepcopy(state)))
        save()
        return rt.decode(stdout if code == 0 else stderr)

    def api(selected):
        value = deepcopy(case['api_contract_without_fingerprint'])
        if selected:
            value['domains'] = {key:value['domains'][key] for key in ('Count','Total')}
            value['sums'] = {'Reply':value['sums']['Reply']}
        return dict(value, fingerprint=hashlib.sha256(canonical(value)).hexdigest())

    def context(raw, body, source_format=False):
        lit = case['context']
        common = {key:deepcopy(lit[key]) for key in ('profile','module','entry','validation','boundaries')}
        common['revision'] = h.blob(raw)
        if source_format:
            return dict(common, format='source', files={'source.vive':raw.decode()})
        functions = deepcopy(lit['functions'])
        functions['run']['body'] = body
        return dict(common, functions=functions, domains=lit['domains'], sums=lit['sums'],
                    resources={}, callers=[], omitted_functions=0)

    def editor(source, provider, body, applied=False):
        revision, provider_revision = expected_revision(source, provider)
        lit = case['editor']
        common = {key:deepcopy(lit[key]) for key in ('profile','experiment','revision_scope','validation','core_admission','boundaries')}
        common.update(revision=revision, provider_revision=provider_revision)
        return dict(common, status='applied', durability='fsync-completed') if applied else dict(common, entry='run', body=body)

    def pair(name, raw):
        nonlocal state
        guard()
        directory = work/name
        directory.mkdir(parents=True)
        source, provider = directory/'source.vive', directory/'provider.vive'
        source.write_bytes(raw)
        source.chmod(case['workspace']['mode'])
        provider.write_text(case['provider_source'])
        for name, body in bodies.items():
            (directory/(name+'.body')).write_text(body)
        state = tree()
        report['mutations'].append(dict(kind='create-pair', source=h.snap(source), provider=h.snap(provider)))
        save()
        return source, provider

    def mutate(label, path, raw):
        nonlocal state
        guard()
        before, key = deepcopy(state), path.relative_to(work).as_posix()
        path.write_bytes(raw)
        after = tree()
        rt.same({k:v for k,v in before.items() if k != key}, {k:v for k,v in after.items() if k != key}, 'mutation changed another file')
        need(path.read_bytes() == raw and before[key]['identity'][5:] == after[key]['identity'][5:], 'wrong external mutation bytes/mode')
        state = after
        report['mutations'].append(dict(kind=label, path=str(path), before=before[key], after=after[key]))
        save()

    def cli(label, action, source, provider, engine, extra=(), code=0, publication=None):
        return run(label, [sys.executable, '-B', ROOT/'surface/vive', *action, source, *extra,
                          '--core-library', provider, '--core-query', engine, '--lake', args.lake], code, publication)

    def ctx(label, source, provider, engine, fmt):
        return run(label, [sys.executable, '-B', ROOT/'surface/tools/context.py', source, '--entry','run',
                          '--dependencies','--format',fmt,'--core-library',provider,'--core-query',engine,'--lake',args.lake])

    def read_state(label, source, provider, engine, raw, body):
        rt.same(cli(label+'-check', ['check'], source, provider, engine), case['check_literal'], 'normal check differs')
        for selected in (False, True):
            rt.same(cli(label+'-api-'+str(selected), ['api'], source, provider, engine,
                        ['--entry','run'] if selected else []), api(selected), 'API differs')
        structured, source_reply = context(raw,body), context(raw,body,True)
        for fmt, expected in (('structured',structured),('source',source_reply),
            ('auto', source_reply if len(canonical(source_reply)) < len(canonical(structured)) else structured)):
            rt.same(ctx(label+'-context-'+fmt, source, provider, engine, fmt), expected, 'ordinary context differs')
        inspected = cli(label+'-inspect', ['edit','inspect'], source, provider, engine, ['--entry','run'])
        rt.same(inspected, editor(source,provider,body), 'combined edit inspection differs')
        report['inspections'].append(dict(label=label, actual=inspected, source_revision=h.blob(raw)))
        return inspected

    def refuse(label, source, provider, engine, revision, body_name, code):
        actual = cli(label, ['edit','apply'], source, provider, engine,
                     ['--entry','run','--expect',revision,'--body-file',source.parent/(body_name+'.body')], 2)
        need(actual['status'] == 'rejected' and (actual.get('code') if code == 'E_STALE' else
             actual.get('diagnostic',{}).get('code')) == code and 'revision' not in actual, 'wrong refusal or publication')

    save()
    try:
        runtime = exact_module(RUNTIME, pin)
        h, rt = runtime['load_source'](runtime['HELPER'],pin), runtime['load_source'](runtime['RETIRE'],pin)
        for path in (Path(__file__).resolve(), RUNTIME, runtime['HELPER'], runtime['RETIRE'], ROOT/'surface/tools/context.py', ROOT/'surface/tools/edit.py', ROOT/'surface/tools/resource_edit.py'):
            bind(path,pin)
        case = rt.decode(bind(CASE,args.case_git))
        frozen = rt.decode(bind(HERE/'cases.json',git('rev-parse',FIXTURE).decode().strip()))
        need(case['schema'] == 'count-bytes-normal-tools-contract/1' and case['engines'] == ['interpreted','compiled'] and len(case['refusals']) == 5, 'wrong frozen tool packet')
        rows = {row['id']:row for row in frozen['use_programs']}
        before = (case['source_prefix']+case['run_header']+case['before_body']+'\n').encode()
        after = (case['source_prefix']+case['run_header']+case['after_body']+'\n').encode()
        need(before == (frozen['prefix']+rows['U01']['body']).encode(), 'before source differs')
        need(after == (frozen['prefix']+rows['U02']['body']).encode(), 'after source differs')
        bodies = {'after':case['after_body']}
        for item in case['refusals']:
            if 'body_edit' in item:
                edit = item['body_edit']
                need(bodies['after'].count(edit['old']) == 1, 'invalid-body edit is not unique')
                bodies[item['id']] = bodies['after'].replace(edit['old'],edit['new'])
        approval = rt.decode(git('show',runtime['BUILD_APPROVAL']+':'+runtime['BUILD_PATH']))['build']
        raw = args.build_report.read_bytes()
        need(h.blob(raw) == approval['report_blob'], 'unapproved actual build report')
        build = json.loads(raw)  # Exact approved historical blob alone permits elapsed floats.
        need(build['status'] == 'passed' and build['revision'] == approval['revision'] and
             build['core_tree'] == approval['core_tree'] and build['tool_artifacts'] == approval['tool_artifacts'], 'actual build differs')
        protected[args.build_report.absolute()] = h.snap(args.build_report.absolute())
        changed = git('diff','--name-only','--no-renames',approval['revision'],pin,'--','core').decode().splitlines()
        need(changed == ['core/spec/SPEC.html','core/spec/SPEC.md'], 'Core delta exceeds two SPEC files')
        review = rt.decode(bind(runtime['REVIEW'],args.core_review_git))
        correspondence = dict(schema='count-bytes-core-docs-review/1',build_approval_git=runtime['BUILD_APPROVAL'],
            build_revision=approval['revision'],build_core_tree=approval['core_tree'],
            reviewed_core_tree=git('rev-parse',pin+':core').decode().strip(),changed_paths=[dict(path=path,
                before=git('rev-parse',approval['revision']+':'+path).decode().strip(),
                after=git('rev-parse',pin+':'+path).decode().strip()) for path in changed])
        rt.same(review['correspondence'],correspondence,'Root Core review differs')
        report['build_correspondence'] = correspondence
        for row in approval['tool_artifacts']:
            path = Path(row['path']); current = h.snap(path)
            rt.same([current['bytes'],current['blob'],current['identity'][:6]], [row['bytes'],row['blob'],row['identity']], 'actual Core ELF differs')
            tools[path] = h.identity(path); report['tools'].append(current)
        need(set(tools) == {CORE/'.lake/build/bin'/name for name in ('vive','declarations','nativeC')}, 'wrong Core tools')
        need(str(args.lake.absolute()) == approval['command'][0], 'Lake differs')
        for path in (Path(sys.executable).resolve(),args.lake.resolve(),args.lake.with_name('lean').resolve(),Path('/usr/sbin/clang').resolve()):
            tools[path] = h.identity(path); report['tools'].append(h.snap(path))
        prerequisite = rt.decode(bind(PREREQUISITE,args.prerequisite_git))
        root = args.runtime_root.absolute(); prior_path = root/'report.json'
        need(root.resolve() == root and root.is_dir() and root.stat().st_uid == os.getuid() and prior_path.resolve() == prior_path, 'unsafe prerequisite root')
        raw = prior_path.read_bytes(); approved_prior = git('rev-parse',PRIOR).decode().strip()
        need(prerequisite['schema'] == 'count-bytes-runtime-prerequisite/1' and
             prerequisite['source_revision'] == approved_prior and prerequisite['report'] == dict(bytes=len(raw),blob=h.blob(raw)), 'Root prerequisite approval differs')
        prior = rt.decode(raw)
        need(prior['status'] == 'passed-count-bytes-source-runtime' and prior['source_revision'] == approved_prior and
             prior['runtime_status'] == prior['behavior_status'] == 'passed' and prior['cleanup_complete'] is True and
             prior['first_failure'] is None and 'cleanup_failure' not in prior and
             prior['expected'] == dict(reference=28,native=168,binaries=39) and
             len(prior['commands']) == 345 and all(row['outcome'] == 'completed' and row['returncode'] == 0 for row in prior['commands']) and
             sum(row['actual']['cases'] for row in prior['reference']) == 28 and len(prior['native']) == 168 and
             len(prior['built_outputs']) == len(prior['cleanup']) == 39 and
             all(row.get('completed') and row['absent'] for row in prior['cleanup']) and
             len(prior['emissions']) == 24 and len(prior['treatments']) == 12 and
             all(row['byte_equal'] and row['executed'] == ['inline'] for row in prior['treatments']), 'prerequisite incomplete')
        rt.same(prior['final_tools'],prior['tools'],'prerequisite final tools differ')
        need(prior['fixture_revision'] == git('rev-parse',FIXTURE).decode().strip() and
             prior['oracle_revision'] == git('rev-parse','369ba76b7').decode().strip() and
             prior['build_approval']['git'] == runtime['BUILD_APPROVAL'], 'prerequisite source/build pins differ')
        rt.same(prior['build_approval']['correspondence'],correspondence,'prerequisite Core correspondence differs')
        rt.same([(r['path'],r['bytes'],r['blob']) for r in prior['tools']], [(r['path'],r['bytes'],r['blob']) for r in report['tools']], 'prerequisite toolchain differs')
        protected[prior_path] = h.snap(prior_path)
        report['runtime_prerequisite'] = dict(approval_git=args.prerequisite_git,report=h.snap(prior_path),
            approval=protected[PREREQUISITE],saved_inspection_witness=prerequisite['review'],
            source_revision=approved_prior,scope='Root externally approves complete raw recount; this receiver checks exact report and bounded completion metadata, not a replacement saved auditor')
        guard()
        mains = {}
        for engine in case['engines']:
            source, provider = pair(engine+'/main',before)
            old = read_state(engine+'-before',source,provider,engine,before,case['before_body'])
            applied = cli(engine+'-apply',['edit','apply'],source,provider,engine,
                ['--entry','run','--expect',old['revision'],'--body-file',source.parent/'after.body'], publication=(source,after))
            rt.same(applied,editor(source,provider,case['after_body'],True),'applied metadata differs')
            current = read_state(engine+'-after',source,provider,engine,after,case['after_body'])
            need(old['revision'] != current['revision'], 'body edit revision did not change')
            refuse(engine+'-old-token',source,provider,engine,old['revision'],'after','E_STALE')
            refuse(engine+'-immutable-index',source,provider,engine,current['revision'],'immutable-index','S_CONTROL')
            refuse(engine+'-root-copy',source,provider,engine,current['revision'],'root-copy','S_VIEW')
            stale_source, stale_provider = pair(engine+'/source-stale',after)
            old_source = cli(engine+'-source-stale-inspect',['edit','inspect'],stale_source,stale_provider,engine,['--entry','run'])
            rt.same(old_source,editor(stale_source,stale_provider,case['after_body']),'source-stale inspection differs')
            mutate(engine+'-external-source-LF',stale_source,b'\n'+after)
            refuse(engine+'-source-stale',stale_source,stale_provider,engine,old_source['revision'],'after','E_STALE')
            stale_source, stale_provider = pair(engine+'/provider-stale',after)
            old_provider = cli(engine+'-provider-stale-inspect',['edit','inspect'],stale_source,stale_provider,engine,['--entry','run'])
            rt.same(old_provider,editor(stale_source,stale_provider,case['after_body']),'provider-stale inspection differs')
            baseline_context = ctx(engine+'-provider-context-before',stale_source,stale_provider,engine,'structured')
            rt.same(baseline_context,context(after,case['after_body']),'provider baseline context differs')
            mutate(engine+'-external-provider-LF',stale_provider,b'\n'+case['provider_source'].encode())
            rt.same(cli(engine+'-provider-check',['check'],stale_source,stale_provider,engine),case['check_literal'],'provider-only check differs')
            rt.same(cli(engine+'-provider-api',['api'],stale_source,stale_provider,engine,['--entry','run']),api(True),'provider-only API differs')
            rt.same(ctx(engine+'-provider-context-after',stale_source,stale_provider,engine,'structured'),baseline_context,'provider-only context revision changed')
            refuse(engine+'-provider-stale',stale_source,stale_provider,engine,old_provider['revision'],'after','E_STALE')
            refreshed = cli(engine+'-provider-refreshed-inspect',['edit','inspect'],stale_source,stale_provider,engine,['--entry','run'])
            rt.same(refreshed,editor(stale_source,stale_provider,case['after_body']),'fresh provider inspection differs')
            need(refreshed['revision'] != old_provider['revision'] and refreshed['provider_revision'] != old_provider['provider_revision'],'provider revisions unchanged')
            mains[engine] = (source,provider)
        report['tool_status'] = 'passed'
        need(len(report['commands']) == 54 and len({row['label'] for row in report['commands']}) == 54 and
             sum(row['expected_exit'] == 2 for row in report['commands']) == 10, 'incomplete normal-tool actor set')
        source, provider = mains['compiled']
        need(source.read_bytes() == after and provider.read_text() == case['provider_source'], 'wrong edited handoff pair')
        guard()
        report['runtime_status'] = 'running'; save()
        argv = [str(RUNTIME),'--source-revision',pin,'--core-review-git',args.core_review_git,
                '--lake',str(args.lake),'--build-report',str(args.build_report),'--artifacts',str(out/'edited-runtime'),
                '--edited-source',str(source),'--edited-provider',str(provider)]
        delegation = dict(source=protected[RUNTIME],argv=argv,outcome='attempted',scope='same-process exact Git runtime main; child targets recorded by that receiver')
        report['runtime_delegation'] = delegation; save()
        previous, stdout, stderr = sys.argv, io.StringIO(), io.StringIO()
        try:
            sys.argv = argv
            with redirect_stdout(stdout), redirect_stderr(stderr):
                result = runtime['main']()
            need(result == 0,'edited runtime did not complete')
            delegation['outcome'] = 'completed'
        finally:
            sys.argv = previous
            (out/'runtime-controller-stdout.txt').write_text(stdout.getvalue())
            (out/'runtime-controller-stderr.txt').write_text(stderr.getvalue())
            save()
        observed = rt.decode((out/'edited-runtime/report.json').read_bytes())
        need(observed['status'] == 'passed-count-bytes-edited-U02' and observed['cohort'] == 'edited-U02' and
             observed['runtime_status'] == observed['behavior_status'] == 'passed' and observed['cleanup_complete'] is True and
             observed['first_failure'] is None and 'cleanup_failure' not in observed and
             observed['source_revision'] == pin and len(observed['treatments']) == 1 and len(observed['emissions']) == 2 and
             observed['treatments'][0]['byte_equal'] and observed['expected'] == dict(reference=1,native=6,binaries=3) and
             sum(row['actual']['cases'] for row in observed['reference']) == 1 and len(observed['native']) == 6 and
             len(observed['cleanup']) == 3 and all(row.get('completed') and row['absent'] for row in observed['cleanup']), 'edited runtime scope incomplete')
        rt.same(observed['edited_source'],h.snap(source),'runtime did not use actual edited path')
        need(not stderr.getvalue(),'unexpected runtime controller stderr')
        guard()
        report['edited_runtime'] = h.snap(out/'edited-runtime/report.json')
        report['final_tools'] = [h.snap(Path(row['path'])) for row in report['tools']]
        rt.same(report['final_tools'],report['tools'],'final tool bytes differ')
        report.update(status='passed-count-bytes-normal-tools-and-edited-U02',runtime_status='passed',runtime_executed=True)
        save()
        print(report['status'])
        return 0
    except BaseException as error:
        report.update(status='failed-count-bytes-normal-tools',first_failure=dict(type=type(error).__name__,message=str(error)))
        report['runtime_status'] = 'failed' if report['runtime_status'] == 'running' else 'not-run'
        save()
        raise


if __name__ == '__main__':
    raise SystemExit(main())
