"""Ordinary pattern/scope tools and an exact, unexecuted edited-runtime handoff.

Run only after Root commits this receiver and selects --source-revision. Example:
  python -B CHECK --source-revision FULL --lake ABS --build-report ABS --artifacts ABS
Use a fresh ignored task directory; repeat separately under python -O. Each run
registers 58 outer CLI actors (29/engine), including ten precise refusals. Inner
ordinary tools really perform serialized Lake dependency builds and Core queries;
their streams/counts are not separately exposed by the ordinary CLI. No runtime
is launched. The later three-literal runtime gate needs its own Root-selected
completed replay approval; the handoff below supplies no execution authority.
"""
import argparse
from copy import deepcopy
import hashlib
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
HERE = ROOT/'surface/tests/pattern-scope-composition/normal-tools'
CONTRACT_GIT = 'e149619ea37cfc6aa6833f9e36c02904714ff57c'
BUILD = '5d8dd9d14ad0ee5f5df065f4926bcf4e2762dce5'
BUILD_TREE = 'f98cf8aa54e78a6624b172588fe17af15c31c8b1'
BUILD_APPROVAL = '5266bb8dd8a96a1c3121dc137229376d2226d1d1'
BUILD_PATH = 'surface/tests/pattern-scope-composition/refresh-build-approval.json'
REVIEW_GIT = 'd5801e3a7feaca95b6f39e216d476ce6f16170ea'
REVIEW_PATH = 'surface/tests/pattern-scope-composition/core-intake-refresh.json'
REVIEW_BLOB = '498e9b1dabf106160c66681662f30f1be030364e'
CORE_TREE = 'f98cf8aa54e78a6624b172588fe17af15c31c8b1'
NORMAL = ROOT/'surface/tests/count-iteration/bytes/normal-tools/normal_tools.py'
SNAPSHOTS = ROOT/'surface/authoring/bytes/record-filter/qualify.py'
JSON_HELPER = ROOT/'surface/tests/resources/count-iteration/runtime.py'
TIMEOUT = 1800


def need(value, message):
    if not value:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, timeout=60)


def exact_module(path, revision):
    """Reuse the Count x Bytes source loader without invoking any receiver main."""
    raw = git('show', revision+':'+path.relative_to(ROOT).as_posix())
    need(path.resolve() == path and path.read_bytes() == raw, 'Git helper differs')
    namespace = {'__name__':'_pattern_normal_'+path.stem, '__file__':str(path)}
    exec(compile(raw, str(path), 'exec'), namespace)
    return namespace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    for name in ('lake', 'build-report', 'artifacts'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    pin = args.source_revision
    need(re.fullmatch('[0-9a-f]{40}', pin), 'full producing revision required')
    args.lake, args.build_report = args.lake.absolute(), args.build_report.absolute()
    out = args.artifacts.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT/'.local') and not out.exists(),
         'fresh canonical ignored task output required')
    need(args.lake.is_absolute() and args.lake.is_file(), 'missing explicit Lake')
    out.mkdir(mode=0o700)
    work, controls = out/'work', out/'controls'
    work.mkdir(mode=0o700)
    controls.mkdir(mode=0o700)
    (out/'diagnostics').mkdir(mode=0o700)
    report = dict(schema='pattern-scope-normal-tools/1', status='running', source_revision=pin,
        commands=[], inputs=[], tools=[], mutations=[], checks=[], inspections=[],
        first_failure=None, model_requests=0, runtime_executed=False, runtime_status='not-run',
        outer_actor_plan=[], expected=dict(commands=58,engines=2,refusals=10),
        limits='Finite ordinary CLI/context/provider-bound body edits. Source-only context revisions '
            'remain unbound to compiler/provider. Inner serialized Lake builds and declaration queries '
            'are real ordinary-tool dependencies, not separately recorded actors. No native/client Core '
            'admission, captured facts, public basis, whole-agent, cost or native theorem claim.')
    protected, tools, aliases, critical_trees, state = {}, {}, {}, {}, None
    h = rt = None

    def save():
        path = out/'report.next.json'
        path.write_text(json.dumps(report, indent=2, allow_nan=False)+'\n')
        path.replace(out/'report.json')

    def regular(path, owned=False):
        info = path.lstat()
        need(path.resolve() == path and stat.S_ISREG(info.st_mode) and
             (not owned or (info.st_uid == os.getuid() and info.st_nlink == 1)),
             'unsafe regular file: '+str(path))
        return h['snap'](path)

    def protect(path):
        row = regular(path)
        protected[path] = row
        report['inputs'].append(row)
        return row

    def retain(path, raw):
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(raw)
        return protect(path)

    def frozen(revision, relative):
        raw = git('show', revision+':'+relative)
        path = ROOT/relative
        need(path.resolve() == path and stat.S_ISREG(path.lstat().st_mode),
             'frozen byte input must be a canonical regular file: '+relative)
        need(path.read_bytes() == raw, 'frozen checkout input differs: '+relative)
        protect(path)
        retain(out/'inputs'/revision/relative, raw)
        return raw

    def tree():
        rows = {}
        for path in sorted(work.rglob('*')):
            info = path.lstat()
            need(path.resolve() == path and info.st_uid == os.getuid(), 'redirected workspace')
            key = path.relative_to(work).as_posix()
            if stat.S_ISDIR(info.st_mode):
                rows[key] = dict(directory=[info.st_dev,info.st_ino,info.st_mode,info.st_uid])
            else:
                rows[key] = regular(path, True)
        return rows

    def guard():
        need(git('rev-parse','HEAD').decode().strip() == pin and
             git('status','--porcelain','--untracked-files=normal') == b'', 'source/HEAD changed')
        for path, row in protected.items():
            rt['same'](regular(path), row, 'immutable input changed: '+str(path))
        for path, row in tools.items():
            rt['same'](h['identity'](path), row, 'actual tool changed: '+str(path))
        for offered, resolved in aliases.items():
            need(offered.resolve() == resolved, 'tool executable alias changed: '+str(offered))
        for path, expected in critical_trees.items():
            info = path.lstat()
            need(path.resolve() == path and stat.S_ISDIR(info.st_mode) and
                 [info.st_dev,info.st_ino,info.st_mode,info.st_uid] == expected,
                 'critical source directory changed: '+str(path))
        if state is not None:
            rt['same'](tree(), state, 'unexpected workspace change')

    def revisions(source, provider):
        manifest = dict(entry=str(provider), sources=[[str(provider),provider.read_bytes().decode('utf-8')]])
        provider_revision = h['blob'](b'vive-core-provider-source-v1\0'+canonical(manifest))
        combined = h['blob'](b'vive-provider-bound-edit-v1\0'+canonical(
            [h['blob'](source.read_bytes()),provider_revision]))
        return combined, provider_revision

    def editor(source, provider, body, entry='plain', applied=False):
        lit = case['editor']
        value = {key:deepcopy(lit[key]) for key in
            ('profile','experiment','revision_scope','validation','core_admission','boundaries')}
        value['revision'], value['provider_revision'] = revisions(source,provider)
        return dict(value,status='applied',durability='fsync-completed') if applied else dict(value,entry=entry,body=body)

    def context(raw, body, source_format=False):
        value = deepcopy(case['context']['structured'])
        value['revision'] = h['blob'](raw)
        value['functions']['choose']['body'] = case['source']['choose_body']
        value['functions']['plain']['body'] = body
        if source_format:
            value = {key:deepcopy(value[key]) for key in
                ('profile','revision','validation','module','entry','boundaries','experimental','public_admission')}
            value.update(format='source',files={'source.vive':raw.decode('utf-8')})
        return value

    def api(selected):
        value = deepcopy(case['api']['selected_without_fingerprint' if selected else 'full_without_fingerprint'])
        return dict(value,fingerprint=hashlib.sha256(canonical(value)).hexdigest())

    flags = ['-O']*min(sys.flags.optimize,2)+['-B']
    env = dict(PATH=str(args.lake.parent)+':/usr/sbin:/usr/bin:/bin',HOME=os.environ['HOME'],
               PYTHONDONTWRITEBYTECODE='1',LC_ALL='C.UTF-8',TZ='UTC',TMPDIR=str(out/'diagnostics'),LEAN_NUM_THREADS='1')
    report.update(child_environment=env,python_optimization=sys.flags.optimize,
        ordinary_query_policy=dict(refresh='core_interface.read_projection runs lake build before each query',
            serialization='ordinary core/.lake/surface-query.lock',
            dependencies={'interpreted':'Vive.Core.Declarations','compiled':'declarations'},
            tool_guard='initial full approved ELF bytes/identity; per-actor stat8; final full bytes/identity',
            interpretation='No zero-build/zero-query or current-source rebuild claim; unexpected ELF replacement refuses'))

    def run(label, argv, code=0, publication=None):
        nonlocal state
        expected = report['outer_actor_plan'][len(report['commands'])]
        rt['same'](dict(label=label,expected_exit=code), expected, 'unregistered outer actor')
        guard()
        before = deepcopy(state)
        directory = out/'streams'/label
        directory.mkdir(parents=True)
        row = dict(label=label,argv=list(map(str,argv)),cwd=str(ROOT),environment=env,
                   timeout=TIMEOUT,expected_exit=code,outcome='attempted',validated=False)
        report['commands'].append(row)
        save()
        process = None
        try:
            with (directory/'stdout.bin').open('xb') as stdout, (directory/'stderr.bin').open('xb') as stderr:
                process = subprocess.Popen(row['argv'],cwd=ROOT,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
                try:
                    row['pid'] = process.pid
                    save()
                    result = process.wait(timeout=TIMEOUT)
                except BaseException as error:
                    try:
                        os.killpg(process.pid,signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        row['termination_failure'] = 'process group unsettled'
                    row.update(outcome='timeout' if isinstance(error,subprocess.TimeoutExpired) else 'interrupted',
                               returncode=process.returncode)
                    raise
                row.update(outcome='completed',returncode=result)
        except BaseException:
            if process is None:
                row['outcome'] = 'spawn-failed'
            raise
        finally:
            for name in ('stdout','stderr'):
                path = directory/(name+'.bin')
                if path.exists():
                    row[name] = regular(path,True)
            save()
        if publication is not None:
            source, raw = publication
            after, key = tree(), source.relative_to(work).as_posix()
            rt['same']({k:v for k,v in after.items() if k != key},
                       {k:v for k,v in before.items() if k != key}, 'edit changed another input/product')
            need(source.read_bytes() == raw and stat.S_IMODE(source.stat().st_mode) == case['workspace']['source_mode'] and
                 after[key]['identity'][:2] != before[key]['identity'][:2], 'wrong publication bytes/mode/inode')
            state = after
        guard()
        stdout, stderr = (directory/'stdout.bin').read_bytes(), (directory/'stderr.bin').read_bytes()
        need(result == code and (not stderr if code == 0 else not stdout), 'wrong tool exit/channel')
        need(b'Traceback (most recent call last)' not in stderr, 'traceback is not a modeled refusal')
        report['checks'].append(dict(label=label,before=before,after=deepcopy(state)))
        save()
        return rt['decode'](stdout if code == 0 else stderr)

    def valid():
        report['commands'][-1]['validated'] = True
        save()

    def cli(label, action, source, provider, engine, extra=(), code=0, publication=None):
        return run(label,[sys.executable,*flags,ROOT/'surface/vive',*action,source,*extra,
            '--core-library',provider,'--core-query',engine,'--lake',args.lake],code,publication)

    def ctx(label, source, provider, engine, fmt):
        return run(label,[sys.executable,*flags,ROOT/'surface/tools/context.py',source,'--entry','plain',
            '--dependencies','--format',fmt,'--core-library',provider,'--core-query',engine,'--lake',args.lake])

    def inspect(label, source, provider, engine, body, entry='plain'):
        value = cli(label,['edit','inspect'],source,provider,engine,['--entry',entry])
        rt['same'](value,editor(source,provider,body,entry),'edit inspection differs')
        report['inspections'].append(dict(label=label,source=regular(source),provider=regular(provider),actual=value))
        valid()
        return value

    def read_state(label, source, provider, engine, raw, body):
        rt['same'](cli(label+'-check',['check'],source,provider,engine),case['flow']['check_literal'],'check differs')
        valid()
        for selected in (False,True):
            rt['same'](cli(label+'-api-'+str(selected),['api'],source,provider,engine,
                ['--entry','via_plain'] if selected else []),api(selected),'full/selected API differs')
            valid()
        structured, source_reply = context(raw,body), context(raw,body,True)
        for fmt, expected in (('structured',structured),('source',source_reply),
                ('auto',source_reply if len(canonical(source_reply)) < len(canonical(structured)) else structured)):
            rt['same'](ctx(label+'-context-'+fmt,source,provider,engine,fmt),expected,'complete context differs')
            valid()
        return inspect(label+'-inspect',source,provider,engine,body)

    def pair(name, raw):
        nonlocal state
        guard()
        directory = work/name
        directory.mkdir(parents=True)
        source, provider = directory/'source.vive', directory/'provider.vive'
        source.write_bytes(raw)
        source.chmod(case['workspace']['source_mode'])
        provider.write_bytes(provider_raw)
        provider.chmod(case['workspace']['provider_mode'])
        state = tree()
        report['mutations'].append(dict(kind='create-owned-pair',source=regular(source,True),provider=regular(provider,True)))
        save()
        return source,provider

    def mutate(label, path, raw):
        nonlocal state
        guard()
        before, key = deepcopy(state), path.relative_to(work).as_posix()
        path.write_bytes(raw)
        after = tree()
        rt['same']({k:v for k,v in before.items() if k != key},{k:v for k,v in after.items() if k != key},
                   'external mutation changed another file')
        need(path.read_bytes() == raw and before[key]['identity'][5:] == after[key]['identity'][5:],
             'external mutation changed mode/ownership/link count')
        state = after
        report['mutations'].append(dict(kind=label,path=str(path),before=before[key],after=after[key]))
        save()

    def refuse(label, source, provider, engine, revision, body_id, code, entry='plain'):
        value = cli(label,['edit','apply'],source,provider,engine,
            ['--entry',entry,'--expect',revision,'--body-file',bodies[body_id]],2)
        need(value.get('status') == 'rejected' and 'revision' not in value and
             (value.get('code') if code == 'E_STALE' else value.get('diagnostic',{}).get('code')) == code,
             'wrong refusal/publication category')
        valid()

    save()
    try:
        # These source-loaded helpers define utilities only. No historical main,
        # runtime setup, provider execution, native compiler or target is called.
        normal = exact_module(NORMAL,pin)
        canonical = normal['canonical']
        h = normal['exact_module'](SNAPSHOTS,pin)
        rt = normal['exact_module'](JSON_HELPER,pin)
        guard()
        contract_git = git('rev-parse',CONTRACT_GIT).decode().strip()
        case = rt['decode'](frozen(contract_git,(HERE/'cases.json').relative_to(ROOT).as_posix()))
        frozen(contract_git,(HERE/'CONTRACT.md').relative_to(ROOT).as_posix())
        after = frozen(contract_git,(HERE/'after.vive').relative_to(ROOT).as_posix())
        need(case['schema'] == 'pattern-scope-normal-tools-contract/1' and
             case['engines'] == ['interpreted','compiled'] and len(case['refusals']) == 5,'wrong frozen packet')
        historical_trust = dict(actual_build='ab2abe19561b66705c342876053edaedc9932f82',
            build_approval='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e',
            core_review_git='b7a3354aebef603656f089b7cb5e6a0e9583885e',
            core_review_path='surface/tests/pattern-scope-composition/core-intake.json',
            core_review_blob='7cb5e487b4299cde9963ac7f06bd3a6d0d7db4ad',
            current_core_tree='d9858203e53558d22fbf10917f3c95acb0e00a07')
        rt['same']({key:case['trust'][key] for key in historical_trust},historical_trust,
                   'frozen contract historical trust tuple differs')
        report['frozen_contract_trust'] = dict(contract_git=contract_git,trust=deepcopy(case['trust']))
        before = frozen(case['source']['git'],case['source']['path'])
        provider_raw = frozen(case['provider']['git'],case['provider']['path'])
        need(h['blob'](provider_raw) == case['provider']['blob'] and not re.search(rb'(?m)^\s*import\b',provider_raw),
             'wrong single-file declaring provider')
        need(frozen(pin,case['provider']['equal_contract_copy']) == provider_raw,'contract provider copy differs')
        old = (case['source']['header']+case['source']['before_body']).encode()
        new = (case['source']['header']+case['source']['after_body']).encode()
        need(before.count(old) == 1 and before.replace(old,new) == after and before.endswith(b'\n') and after.endswith(b'\n'),
             'literal whole-body splice differs')
        unused_body = '{\n  Ok(n) := echo(x) else { return 0; }\n  return n;\n}'
        need(before.count(unused_body.encode()) == 1,'frozen unused helper body differs')
        for relative in [Path(__file__).resolve().relative_to(ROOT).as_posix(),
                *[p.relative_to(ROOT).as_posix() for p in (NORMAL,SNAPSHOTS,JSON_HELPER)]]:
            frozen(pin,relative)
        for line in git('ls-tree','-r',pin,'--','surface/compiler','surface/tools','surface/vive').decode().splitlines():
            header,relative = line.split('\t')
            mode,kind,_ = header.split()
            need(mode in ('100644','100755') and kind == 'blob','nonregular compiler/tool source')
            frozen(pin,relative)
        review_raw = frozen(REVIEW_GIT,REVIEW_PATH)
        need(h['blob'](review_raw) == REVIEW_BLOB,'Root fixed intake object differs')
        review = rt['decode'](review_raw)
        need(review['schema'] == 'pattern-scope-Core-source-correspondence/2' and
             review['status'] == 'Root-approved-exact-fresh-build' and
             [review[k] for k in ('actual_build_revision','actual_build_approval_git','actual_build_core_tree','reviewed_core_tree')] ==
             [BUILD,BUILD_APPROVAL,BUILD_TREE,CORE_TREE],'wrong fixed Core correspondence')
        need(git('rev-parse',pin+':core').decode().strip() == CORE_TREE,'unknown current Core tree')
        rt['same'](review['changed_paths'],[],'fixed refresh profile permits no new Core postimage delta')
        supplement = dict(contract_git=contract_git,
            contract_path='surface/tests/pattern-scope-composition/normal-tools/cases.json',
            frozen_trust=historical_trust,classification='Root-reviewed-installation-only-replacement',
            replacement_actual_build=BUILD,replacement_build_approval_git=BUILD_APPROVAL,
            replacement_core_tree=CORE_TREE,
            unchanged='All frozen Source/body/API/context/editor/rejection/behavior literals and historical qualification labels')
        rt['same'](review['normal_tools_contract_supplement'],supplement,
                   'missing or nonexact Root-approved contract installation supplement')
        report['contract_installation_correspondence'] = dict(supplement=supplement,
            current_intake=dict(git=REVIEW_GIT,path=REVIEW_PATH,blob=REVIEW_BLOB),
            boundary='New installation approval only; frozen ab2/e4/b7 trust remains explicitly historical')
        rt['same'](git('diff','--name-only','--no-renames',BUILD,pin,'--','core').decode().splitlines(),
                   [row['path'] for row in review['changed_paths']],'Core delta exceeds closed intake')
        for row in review['changed_paths']:
            for revision,key in ((BUILD,'before'),(pin,'after')):
                need(git('rev-parse',revision+':'+row['path']).decode().strip() == row[key] and
                     git('ls-tree',revision,'--',row['path']).decode().split()[0] == row[key+'_mode'],
                     'reviewed Core path/blob/mode differs')
        critical = review['unchanged_compiler_runtime_tool_build_and_embedded_inputs']
        need(len(critical) == 16,'incomplete critical-input review')
        report['critical_input_records'] = []
        for row in critical:
            need(row['before'] == row['after'] and all(git('rev-parse',revision+':'+row['path']).decode().strip() == row['before']
                 for revision in (BUILD,pin)), 'critical build input differs')
            records = []
            for revision in (BUILD,pin):
                header, relative = git('ls-tree',revision,'--',row['path']).decode().rstrip('\n').split('\t')
                mode, kind, object_id = header.split()
                need(relative == row['path'] and object_id == row['before'],'critical Git record differs')
                records.append([mode,kind,object_id])
            rt['same'](records[0],records[1],'critical Git mode/kind/object changed')
            mode, kind, object_id = records[0]
            if kind == 'tree':
                path = ROOT/row['path']
                info = path.lstat()
                need(mode == '040000' and path.resolve() == path and stat.S_ISDIR(info.st_mode),
                     'critical Git tree is not a canonical non-symlink directory')
                critical_trees[path] = [info.st_dev,info.st_ino,info.st_mode,info.st_uid]
            else:
                need(kind == 'blob' and mode in ('100644','100755'),'unsupported critical Git input kind')
                frozen(pin,row['path'])
            report['critical_input_records'].append(dict(path=row['path'],mode=mode,kind=kind,object=object_id))
        need({path.relative_to(ROOT).as_posix() for path in critical_trees} ==
             {'core/Vive','core/runtime','core/tools'},'fixed critical directory inventory differs')
        # Tree objects are not file-byte snapshots. Their tracked bytes and
        # membership are bound by fixed build/current Git correspondence plus
        # the clean whole-checkout/HEAD guard before/after every actor. Ignored
        # installed products retain the ordinary installation trust boundary.
        report['critical_tree_policy'] = 'Exact Git tree/mode plus canonical directory identity; tracked bytes/membership use fixed correspondence and global clean HEAD/status guards; ordinary ignored installation inputs remain trusted'
        authority = rt['decode'](frozen(BUILD_APPROVAL,BUILD_PATH))
        rt['same']([authority['schema'],authority['status']],
                   ['pattern-scope-refresh-build-approval/1','Root-approved-completed-actual-build'],
                   'wrong fixed fresh-build authority')
        approval = authority['build']
        raw = args.build_report.read_bytes()
        need(h['blob'](raw) == approval['report_blob'] == review['build_report_blob'],'unapproved actual build report')
        build = json.loads(raw)  # Only this exact approved historical object permits elapsed floats.
        need(build['schema'] == 'Vive-actual-Core-build/1' and build['first_failure'] is None,
             'actual fresh-build schema/failure differs')
        need([build[k] for k in ('revision','core_tree','status','exit_code')] == [BUILD,BUILD_TREE,'passed',0],
             'actual build mislabeled/failed')
        rt['same'](build['command'],approval['command'],'actual refresh command differs')
        rt['same'](build['environment'],approval['environment'],'actual refresh environment differs')
        rt['same'](build['command'],[str(args.lake),'build','Vive','vive','declarations','nativeC'],
                   'wrong actual refresh target set/order')
        rt['same'](build['target_directory'],str(CORE/'.lake/build'),'wrong actual refresh target directory')
        rt['same'](build['source_paths'],git('ls-tree','-r','--name-only',BUILD,'--','core').decode().splitlines(),
                   'actual refresh source path inventory differs')
        need(len(build['commands']) == 1,'actual refresh command inventory differs')
        command = build['commands'][0]
        rt['same']({k:command[k] for k in ('label','argv','cwd','outcome','returncode')},
                   dict(label='actual-Core-refresh',argv=build['command'],cwd=approval['cwd'],
                        outcome='completed',returncode=0),'actual refresh command incomplete')
        need(approval['cwd'] == str(CORE),'actual refresh cwd differs')
        for key in ('stdout','stderr'):
            stream = command[key]
            need(type(stream['bytes']) is int and stream['bytes'] >= 0 and
                 type(stream['identity']) is list and len(stream['identity']) == 6 and
                 re.fullmatch('[0-9a-f]{40}',stream['blob']), 'actual build stream record incomplete')
        rt['same'](build['tool_artifacts'],approval['tool_artifacts'],'actual build artifact inventory differs')
        rt['same'](review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+name,bytes=row['bytes'],blob=row['blob'])
            for name,row in zip(('vive','declarations','nativeC'),approval['tool_artifacts'])],'portable intake projection differs')
        protect(args.build_report)
        retain(out/'actual-build.json',raw)
        need(str(args.lake) == approval['command'][0],'actual Lake path differs')
        for name,expected in zip(('vive','declarations','nativeC'),approval['tool_artifacts']):
            path = CORE/'.lake/build/bin'/name
            actual = regular(path)
            rt['same'](dict(path=str(path),bytes=actual['bytes'],blob=actual['blob'],identity=actual['identity'][:6]),
                       expected,'actual approved Core ELF differs')
            tools[path] = h['identity'](path)
            report['tools'].append(actual)
        for offered in (Path(sys.executable),args.lake,args.lake.with_name('lean')):
            path = offered.resolve()
            aliases[offered] = path
            tools[path] = h['identity'](path)
            report['tools'].append(regular(path))
        report['tool_aliases'] = {str(path):str(resolved) for path,resolved in aliases.items()}
        report['Core_correspondence'] = dict(git=REVIEW_GIT,path=REVIEW_PATH,blob=REVIEW_BLOB,review=review)
        report['build_approval'] = dict(git=BUILD_APPROVAL,path=BUILD_PATH,build=approval)
        report['contract_git'] = contract_git
        bodies = {}
        for name,body in [('after',case['source']['after_body']),
                          *[(row['id'],row['body']) for row in case['refusals'] if row['id'] in
                            ('same-function-using-pattern','unused-helper-name')]]:
            path = controls/(name+'.body')
            retain(path,body.encode())
            bodies[name] = path
        labels = []
        for engine in case['engines']:
            for phase in ('before','after'):
                if phase == 'after':
                    labels.append((engine+'-apply',0))
                labels.extend((engine+'-'+phase+'-'+suffix,0) for suffix in
                    ('check','api-False','api-True','context-structured','context-source','context-auto','inspect'))
            labels.extend((engine+'-'+suffix,code) for suffix,code in
                [('old-before-token',2),('fresh-plain-inspect',0),('same-function-using-pattern',2),
                 ('fresh-unused-inspect',0),('unused-helper-name',2),('source-stale-inspect',0),
                 ('source-byte-stale',2),('provider-stale-inspect',0),('provider-context-before',0),
                 ('provider-byte-stale',2),('provider-check',0),('provider-api',0),
                 ('provider-context-after',0),('provider-refreshed-inspect',0)])
        report['outer_actor_plan'] = [dict(label=label,expected_exit=code) for label,code in labels]
        need(len(labels) == 58 and len(set(label for label,_ in labels)) == 58,'incorrect actor plan')
        retain(out/'plan.json',canonical(dict(actors=report['outer_actor_plan'],contract_git=contract_git,
            runtime_executed=False,behavior_literals=case['behavior_literals']))+b'\n')
        guard()
        save()
        mains = {}
        for engine in case['engines']:
            source,provider = pair(engine+'/main',before)
            old = read_state(engine+'-before',source,provider,engine,before,case['source']['before_body'])
            result = cli(engine+'-apply',['edit','apply'],source,provider,engine,
                ['--entry','plain','--expect',old['revision'],'--body-file',bodies['after']],publication=(source,after))
            rt['same'](result,editor(source,provider,case['source']['after_body'],applied=True),'applied envelope differs')
            valid()
            current = read_state(engine+'-after',source,provider,engine,after,case['source']['after_body'])
            need(old['revision'] != current['revision'] and old['provider_revision'] == current['provider_revision'],
                 'successful edit revision relationship differs')
            refuse(engine+'-old-before-token',source,provider,engine,old['revision'],'after','E_STALE')
            fresh = inspect(engine+'-fresh-plain-inspect',source,provider,engine,case['source']['after_body'])
            refuse(engine+'-same-function-using-pattern',source,provider,engine,fresh['revision'],'same-function-using-pattern','S_SCOPE')
            fresh = inspect(engine+'-fresh-unused-inspect',source,provider,engine,unused_body,'unused_guard')
            refuse(engine+'-unused-helper-name',source,provider,engine,fresh['revision'],'unused-helper-name','S_NAME','unused_guard')
            stale_source,stale_provider = pair(engine+'/source-stale',after)
            fresh = inspect(engine+'-source-stale-inspect',stale_source,stale_provider,engine,case['source']['after_body'])
            mutate(engine+'-external-source-LF',stale_source,b'\n'+after)
            refuse(engine+'-source-byte-stale',stale_source,stale_provider,engine,fresh['revision'],'after','E_STALE')
            stale_source,stale_provider = pair(engine+'/provider-stale',after)
            fresh = inspect(engine+'-provider-stale-inspect',stale_source,stale_provider,engine,case['source']['after_body'])
            previous_context = ctx(engine+'-provider-context-before',stale_source,stale_provider,engine,'structured')
            rt['same'](previous_context,context(after,case['source']['after_body']),'provider baseline context differs')
            valid()
            mutate(engine+'-external-provider-LF',stale_provider,b'\n'+provider_raw)
            refuse(engine+'-provider-byte-stale',stale_source,stale_provider,engine,fresh['revision'],'after','E_STALE')
            rt['same'](cli(engine+'-provider-check',['check'],stale_source,stale_provider,engine),
                       case['flow']['check_literal'],'provider-only check differs')
            valid()
            rt['same'](cli(engine+'-provider-api',['api'],stale_source,stale_provider,engine),api(False),'provider-only full API differs')
            valid()
            rt['same'](ctx(engine+'-provider-context-after',stale_source,stale_provider,engine,'structured'),
                       previous_context,'provider-only complete context changed')
            valid()
            refreshed = inspect(engine+'-provider-refreshed-inspect',stale_source,stale_provider,engine,case['source']['after_body'])
            need(refreshed['revision'] != fresh['revision'] and refreshed['provider_revision'] != fresh['provider_revision'] and
                 stale_source.read_bytes() == after,'provider freshness relationship differs')
            mains[engine] = source,provider
        need(len(report['commands']) == 58 and sum(row['expected_exit'] == 2 for row in report['commands']) == 10 and
             all(row['validated'] for row in report['commands']),'outer actor set incomplete')
        guard()
        report['final_tools'] = [regular(Path(row['path'])) for row in report['tools']]
        rt['same'](report['final_tools'],report['tools'],'final actual tool bytes/identity changed')
        source,provider = mains['compiled']
        need(source.read_bytes() == after and provider.read_bytes() == provider_raw and
             stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(provider.stat().st_mode) == 0o640,'wrong edited handoff pair')
        handoff = dict(schema='pattern-scope-edited-tool-handoff/1',status='verified-tools-runtime-not-run',
            source_revision=pin,contract_git=contract_git,engine='compiled',source=regular(source,True),
            provider=regular(provider,True),source_mode=0o640,provider_mode=0o640,
            Source_blob=h['blob'](after),provider_blob=h['blob'](provider_raw),
            Core_correspondence=report['Core_correspondence'],build_approval=report['build_approval'],
            actual_tools=report['final_tools'],behavior_literals=deepcopy(case['behavior_literals']),
            physical_literal=deepcopy(case['physical_literal']),runtime_plan=deepcopy(case['edited_runtime_handoff']),
            runtime_executed=False,runtime_prerequisite='not-selected: Root must independently approve completed original replay/cleanup',
            authority='Verified tool transaction only; not runtime admission or an edit/execution grant')
        retain(out/'edited-runtime-handoff.json',canonical(handoff)+b'\n')
        guard()
        report.update(status='passed-pattern-scope-normal-tools-runtime-not-run',tool_status='passed',
                      edited_runtime_handoff=regular(out/'edited-runtime-handoff.json'))
        save()
        print(report['status'])
        return 0
    except BaseException as error:
        report.update(status='failed-pattern-scope-normal-tools',first_failure=dict(type=type(error).__name__,message=str(error)))
        save()
        raise


if __name__ == '__main__':
    raise SystemExit(main())
