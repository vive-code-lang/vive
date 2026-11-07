"""Prospective #316 wrapper tools; source-only draft, not run by its author.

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
HERE = ROOT/'surface/tests/pattern-in-scope/normal-tools'
CONTRACT_GIT = '4c9740a55fcc2cd2bd5e8386cb77e5bf874c40c9'
BUILD = 'fbc5e80fc795024f12d9307a948958c1de44eb11'
BUILD_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
BUILD_APPROVAL = '82309b561a213af02744c0fa1cb379186d00dbb1'
BUILD_PATH = 'surface/tests/pattern-in-scope/build-approval.json'
REVIEW_GIT = '7b33caca835a4dd42c58e4c384dbdfc2f7f81222'
REVIEW_PATH = 'surface/tests/pattern-in-scope/core-intake.json'
REVIEW_BLOB = '7d096b0295c97ec52831dd1f4b3d87d7d5a8b76d'
CORE_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
BUILD_BLOB = '8e0ef4efd8b10c844277f16147935828448b020a'
CRITICAL = ('core/Vive','core/runtime','core/tools','core/FrontendMain.lean','core/NativeMain.lean',
    'core/HostOwnMain.lean','core/PackageMain.lean','core/Vive.lean','core/lakefile.toml',
    'core/lake-manifest.json','core/lean-toolchain','core/std/structural_keys.vive',
    'core/std/byte_scans.vive','core/std/byte_search.vive','core/std/word_byte_lanes.vive',
    'core/std/ieee_bits.vive','core/ViveKeySource.lean','core/ViveScanSources.lean')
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
    need(Path(__file__).resolve() == HERE/'check.py', 'promote and commit this receiver before tool execution')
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
    report = dict(schema='pattern-in-scope-normal-tools/1', status='running', source_revision=pin,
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
        rt['no_initializers']()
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

    def editor(source, provider, body, entry='run', applied=False):
        lit = case['editor']
        value = {key:deepcopy(lit[key]) for key in
            ('profile','experiment','revision_scope','validation','core_admission','boundaries')}
        value['revision'], value['provider_revision'] = revisions(source,provider)
        return dict(value,status='applied',durability='fsync-completed') if applied else dict(value,entry=entry,body=body)

    def context(raw, body, source_format=False):
        value = deepcopy(case['context']['structured'])
        value['revision'] = h['blob'](raw)
        value['functions']['worker']['body'] = case['source']['worker_body']
        value['functions']['run']['body'] = body
        if source_format:
            value = {key:deepcopy(value[key]) for key in
                ('profile','revision','validation','module','entry','boundaries','experimental','public_admission')}
            value.update(format='source',files={'source.vive':raw.decode('utf-8')})
        return value

    def api(selected):
        return deepcopy(case['api']['selected_run' if selected else 'full'])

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
        return run(label,[sys.executable,*flags,ROOT/'surface/tools/context.py',source,'--entry','run',
            '--dependencies','--format',fmt,'--core-library',provider,'--core-query',engine,'--lake',args.lake])

    def inspect(label, source, provider, engine, body, entry='run'):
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
                ['--entry','run'] if selected else []),api(selected),'full/selected API differs')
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
        before = deepcopy(state) if state is not None else tree()
        directory = work/name
        directory.mkdir(parents=True)
        source, provider = directory/'source.vive', directory/'provider.vive'
        source.write_bytes(raw)
        source.chmod(case['workspace']['source_mode'])
        provider.write_bytes(provider_raw)
        provider.chmod(case['workspace']['provider_mode'])
        after = tree()
        rt['same']({key:after[key] for key in before},before,'pair creation changed an existing workspace entry')
        parts = directory.relative_to(work).parts
        allowed = {'/'.join(parts[:i]) for i in range(1,len(parts)+1)} | {
            source.relative_to(work).as_posix(),provider.relative_to(work).as_posix()}
        rt['same'](sorted(set(after)-set(before)),sorted(allowed-set(before)),
                   'pair creation registered an unrelated workspace entry')
        state = after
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

    def refuse(label, source, provider, engine, revision, row_id, body_id='after'):
        rule = next(row for row in case['refusals'] if row['id'] == row_id)
        value = cli(label,['edit','apply'],source,provider,engine,
            ['--entry','run','--expect',revision,'--body-file',bodies[body_id]],2)
        code = rule['stderr'].get('code',rule['stderr'].get('diagnostic.code'))
        need(value.get('status') == 'rejected' and 'revision' not in value and
             (value.get('code') if code == 'E_STALE' else value.get('diagnostic',{}).get('code')) == code,
             'wrong refusal/publication category')
        if code == 'E_STALE':
            need(set(value) == {'status','code','message'} and type(value['message']) is str,
                 'unexpected stale refusal envelope')
        else:
            need(set(value) == {'status','diagnostic'} and
                 set(value['diagnostic']) <= {'code','message','line','column','source'} and
                 type(value['diagnostic']['message']) is str,'unexpected language refusal envelope')
        if 'anchor' in rule:
            anchor,diagnostic = rule['anchor'],value['diagnostic']
            rt['same']([diagnostic['line'],diagnostic['column']],
                       [anchor['line'],anchor['column']],'manual diagnostic anchor differs')
            raw_body = bodies[body_id].read_bytes()
            if anchor['basis'] == 'replacement fragment':
                text = raw_body.decode('utf-8')
            else:
                raw_source = source.read_bytes()
                old = (case['source']['header']+case['source']['after_body']).encode()
                new = case['source']['header'].encode()+raw_body
                need(raw_source.count(old) == 1,'refusal proposed-body splice ambiguous')
                text = raw_source.replace(old,new).decode('utf-8')
            need(text.splitlines()[anchor['line']-1][anchor['column']-1:].startswith(anchor['token']),
                 'frozen manual anchor does not name its authored token')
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
        relative = lambda name:(HERE/name).relative_to(ROOT).as_posix()
        case = rt['decode'](frozen(contract_git,relative('cases.json')))
        frozen(contract_git,relative('CONTRACT.md'))
        need(case['schema'] == 'pattern-in-scope-ordinary-wrapper-tools-contract/1' and
             case['workspace']['engines'] == ['interpreted','compiled'] and len(case['refusals']) == 5,
             'wrong frozen #316 normal-tool packet')
        report['facts_boundary'] = dict(exercised=False,rule=deepcopy(case['facts_boundary']),
            scope='No facts/captured-worker/B06 request; this gate does not grant or qualify those interfaces')
        before = frozen(contract_git,relative('before.vive'))
        after = frozen(contract_git,relative('after.vive'))
        provider_raw = frozen(contract_git,relative('provider.vive'))
        need(provider_raw == frozen(case['provider']['git'],case['provider']['path']) and
             h['blob'](provider_raw) == case['provider']['blob'] and
             not re.search(rb'(?m)^\s*import\b',provider_raw),'wrong exact single declaring provider')
        basis = frozen(case['source']['basis_git'],case['source']['basis_path'])
        for transform in case['source']['basis_transformations']:
            if 'append' in transform:basis += transform['append'].encode()
            else:
                need(basis.count(transform['old'].encode()) == transform['count'],'basis transformation ambiguous')
                basis = basis.replace(transform['old'].encode(),transform['new'].encode())
        need(basis == before,'complete independently frozen wrapper source differs from basis recipe')
        old_body = (case['source']['header']+case['source']['before_body']).encode()
        new_body = (case['source']['header']+case['source']['after_body']).encode()
        need(before.count(old_body) == 1 and before.replace(old_body,new_body) == after and
             before.endswith(b'\n') and after.endswith(b'\n'),'exact whole-body splice differs')
        for relative_path in [Path(__file__).resolve().relative_to(ROOT).as_posix(),
                *[q.relative_to(ROOT).as_posix() for q in (NORMAL,SNAPSHOTS,JSON_HELPER)]]:
            frozen(pin,relative_path)
        for line in git('ls-tree','-r',pin,'--','surface/compiler','surface/tools','surface/vive').decode().splitlines():
            header,relative_path = line.split('\t');mode,kind,_ = header.split()
            need(mode in ('100644','100755') and kind == 'blob','nonregular compiler/tool source')
            frozen(pin,relative_path)
        review_raw = frozen(REVIEW_GIT,REVIEW_PATH)
        authority_raw = frozen(BUILD_APPROVAL,BUILD_PATH)
        need(h['blob'](review_raw) == REVIEW_BLOB and h['blob'](authority_raw) == BUILD_BLOB,
             'Root fixed new intake/approval object differs')
        review,authority = rt['decode'](review_raw),rt['decode'](authority_raw)
        rt['same']([review['schema'],review['status']],
            ['pattern-in-scope-Core-source-correspondence/1','Root-approved-exact-fresh-build'],'wrong #316 intake')
        rt['same']([authority['schema'],authority['status']],
            ['pattern-in-scope-build-approval/1','Root-approved-completed-actual-build'],'wrong #316 actual-build authority')
        rt['same']([review[k] for k in ('actual_build_revision','actual_build_approval_git','actual_build_core_tree','reviewed_core_tree')],
            [BUILD,BUILD_APPROVAL,BUILD_TREE,CORE_TREE],'closed new build/intake tuple differs')
        reader = review['provider_profiles']['reader']
        need(reader['source_count'] == len(reader['closure']) == 1,'Reader intake closure is not one complete source')
        member = reader['closure'][0]
        need(member['kind'] == 'contract-copy' and reader['root']['path'] == member['path'],
             'unreviewed Reader materialization')
        reviewed_provider = frozen(member['source_git'],member['path'])
        need(reviewed_provider == provider_raw and member['blob'] == h['blob'](provider_raw) and
             member['bytes'] == len(provider_raw) and member['mode'] == '100644',
             'whole reviewed Reader source differs from frozen copied provider')
        report['provider_intake'] = dict(profile='reader',source=deepcopy(member),
            full_interface_identity=deepcopy(reader['interface']),
            boundary='Root-approved whole interface; each ordinary tool freshly queries this exact relocated one-file source. Inner full query replies are not separate outer actors.')
        rt['same'](git('rev-parse',pin+':core').decode().strip(),CORE_TREE,'current Core not exact fbc tree')
        rt['same'](git('rev-parse',BUILD+':core').decode().strip(),BUILD_TREE,'actual build tree differs')
        rt['same'](review['changed_paths'],[],'no Core delta is approved')
        rt['same'](git('diff','--name-only','--no-renames',BUILD,pin,'--','core').decode().splitlines(),[],
            'current Core exceeds fixed build approval')
        approval = authority['build'];raw = args.build_report.read_bytes()
        need(h['blob'](raw) == approval['report_blob'] == review['build_report_blob'],'wrong exact actual fbc build report')
        build = json.loads(raw)  # Exact approved build object only: elapsed floats are host metadata.
        rt['same']([build[k] for k in ('schema','revision','core_tree','status','exit_code','controller_exit_code','first_failure')],
            ['Vive-actual-Core-build/1',BUILD,BUILD_TREE,'passed',0,0,None],'actual fbc build failed/incomplete')
        for key in ('command','environment','tool_artifacts'):
            rt['same'](build[key],approval[key],'actual build '+key+' differs')
        rt['same'](build['command'],[str(args.lake),'build','Vive','vive','declarations','nativeC'],
            'wrong exact actual build command')
        rt['same']([build['admission_approval'],build['theorem_audit']],[False,'not-run'],
            'build metadata must not grant admission or stand in for separate Audit9930')
        rt['same']([build['target_directory'],approval['cwd']],[str(CORE/'.lake/build'),str(CORE)],'wrong build roots')
        rt['same']([r['path'] for r in build['critical_inputs']],list(CRITICAL),'critical18 inventory')
        need(review['critical_input_count'] == 18,'intake critical count')
        report['critical_input_records'] = []
        for row in build['critical_inputs']:
            records = []
            for revision in (BUILD,pin):
                head,actual_path = git('ls-tree',revision,'--',row['path']).decode().rstrip('\n').split('\t')
                mode,kind,obj = head.split();records.append([mode,kind,obj])
                rt['same']([actual_path,mode,kind,obj],[row[k] for k in ('path','mode','kind','object')],
                    'critical full Git record differs')
            rt['same'](records[0],records[1],'critical input changed')
            mode,kind,obj = records[0];path = ROOT/row['path']
            if kind == 'tree':
                info = path.lstat()
                need(mode == '040000' and path.resolve() == path and stat.S_ISDIR(info.st_mode),'redirected critical tree')
                critical_trees[path] = [info.st_dev,info.st_ino,info.st_mode,info.st_uid]
            else:
                need(kind == 'blob' and mode in ('100644','100755'),'unknown critical kind')
                frozen(pin,row['path'])
                rt['same']([row['file']['path'],row['file']['blob']],[str(path),obj],'build critical file fact differs')
            report['critical_input_records'].append({k:row[k] for k in ('path','mode','kind','object')})
        rt['same'](build['tracked_core_inputs'],git('ls-tree','-r',BUILD,'--','core').decode().splitlines(),
            'full Core object/mode inventory differs')
        rt['same'](build['source_paths'],git('ls-tree','-r','--name-only',BUILD,'--','core').decode().splitlines(),
            'full Core source path inventory differs')
        need(len(build['commands']) == 1,'actual build command inventory')
        command = build['commands'][0]
        rt['same']([command[k] for k in ('label','argv','cwd','outcome','returncode','launched','completed')],
            ['actual-Core-refresh',build['command'],str(CORE),'completed',0,True,True],'actual build actor incomplete')
        for key in ('stdout','stderr'):
            stream = command[key]
            need(type(stream['bytes']) is int and stream['bytes'] >= 0 and type(stream['identity']) is list and
                 len(stream['identity']) == 6 and re.fullmatch('[0-9a-f]{40}',stream['blob']),'actual build stream metadata')
        rt['same'](review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+name,bytes=r['bytes'],blob=r['blob'])
            for name,r in zip(('vive','declarations','nativeC'),approval['tool_artifacts'])],'intake ELF projection differs')
        need(len(approval['tool_artifacts']) == 3,'three ordered actual ELF artifacts required')
        protect(args.build_report);retain(out/'actual-build.json',raw)
        report['critical_tree_policy'] = 'Full clean fixed HEAD/Core tree, current/compiler/tool byte guards and canonical critical directory identities; ordinary ignored installation/cache/OS trust retained'
        report['installation_history'] = deepcopy(approval['incremental_observation'])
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
        for name,filename in [('after','after.body'),('nonterminal-pattern-else','nonterminal.body'),
                              ('body-to-EOF-escape','escape.body')]:
            wire = frozen(contract_git,relative(filename))
            need(wire.endswith(b'\n') and not wire.endswith(b'\n\n'),'exactly one body transport LF required')
            body = wire[:-1]  # Exactly the frozen transport LF; no strip/normalization.
            if name == 'after':
                need(body == case['source']['after_body'].encode(),'after body literal mismatch')
            path = controls/(name+'.body');retain(path,body);bodies[name] = path
        before_body = frozen(contract_git,relative('before.body'))
        need(before_body == case['source']['before_body'].encode()+b'\n','before body transport recipe differs')
        labels = []
        for engine in case['workspace']['engines']:
            for phase in ('before','after'):
                if phase == 'after':
                    labels.append((engine+'-apply',0))
                labels.extend((engine+'-'+phase+'-'+suffix,0) for suffix in
                    ('check','api-False','api-True','context-structured','context-source','context-auto','inspect'))
            labels.extend((engine+'-'+suffix,code) for suffix,code in
                [('old-before-token',2),('fresh-run-inspect',0),('nonterminal-pattern-else',2),
                 ('fresh-escape-inspect',0),('body-to-EOF-escape',2),('source-stale-inspect',0),
                 ('source-LF-stale',2),('provider-stale-inspect',0),('provider-context-before',0),
                 ('provider-LF-stale',2),('provider-check',0),('provider-api',0),
                 ('provider-context-after',0),('provider-refreshed-inspect',0)])
        report['outer_actor_plan'] = [dict(label=label,expected_exit=code) for label,code in labels]
        need(len(labels) == 58 and len(set(label for label,_ in labels)) == 58,'incorrect actor plan')
        retain(out/'plan.json',canonical(dict(actors=report['outer_actor_plan'],contract_git=contract_git,
            runtime_executed=False,behavior_literals=case['behavior_literals']))+b'\n')
        guard()
        save()
        mains = {}
        for engine in case['workspace']['engines']:
            source,provider = pair(engine+'/main',before)
            old = read_state(engine+'-before',source,provider,engine,before,case['source']['before_body'])
            result = cli(engine+'-apply',['edit','apply'],source,provider,engine,
                ['--entry','run','--expect',old['revision'],'--body-file',bodies['after']],publication=(source,after))
            rt['same'](result,editor(source,provider,case['source']['after_body'],applied=True),'applied envelope differs')
            valid()
            current = read_state(engine+'-after',source,provider,engine,after,case['source']['after_body'])
            need(old['revision'] != current['revision'] and old['provider_revision'] == current['provider_revision'],
                 'successful edit revision relationship differs')
            refuse(engine+'-old-before-token',source,provider,engine,old['revision'],'old-before-token')
            fresh = inspect(engine+'-fresh-run-inspect',source,provider,engine,case['source']['after_body'])
            refuse(engine+'-nonterminal-pattern-else',source,provider,engine,fresh['revision'],
                   'nonterminal-pattern-else','nonterminal-pattern-else')
            fresh = inspect(engine+'-fresh-escape-inspect',source,provider,engine,case['source']['after_body'])
            refuse(engine+'-body-to-EOF-escape',source,provider,engine,fresh['revision'],
                   'body-to-EOF-escape','body-to-EOF-escape')
            stale_source,stale_provider = pair(engine+'/source-stale',after)
            fresh = inspect(engine+'-source-stale-inspect',stale_source,stale_provider,engine,case['source']['after_body'])
            mutate(engine+'-external-source-LF',stale_source,b'\n'+after)
            refuse(engine+'-source-LF-stale',stale_source,stale_provider,engine,fresh['revision'],'source-LF-stale')
            stale_source,stale_provider = pair(engine+'/provider-stale',after)
            fresh = inspect(engine+'-provider-stale-inspect',stale_source,stale_provider,engine,case['source']['after_body'])
            previous_context = ctx(engine+'-provider-context-before',stale_source,stale_provider,engine,'structured')
            rt['same'](previous_context,context(after,case['source']['after_body']),'provider baseline context differs')
            valid()
            mutate(engine+'-external-provider-LF',stale_provider,b'\n'+provider_raw)
            refuse(engine+'-provider-LF-stale',stale_source,stale_provider,engine,fresh['revision'],'provider-LF-stale')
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
        handoff = dict(schema='pattern-in-scope-edited-tool-handoff/1',status='verified-tools-runtime-not-run',
            source_revision=pin,contract_git=contract_git,engine='compiled',source=regular(source,True),
            provider=regular(provider,True),source_mode=0o640,provider_mode=0o640,
            Source_blob=h['blob'](after),provider_blob=h['blob'](provider_raw),
            Core_correspondence=report['Core_correspondence'],build_approval=report['build_approval'],
            actual_tools=report['final_tools'],behavior_literals=deepcopy(case['behavior_literals']),
            runtime_plan=deepcopy(case['edited_runtime_handoff']),
            runtime_executed=False,runtime_prerequisite='not-selected: Root must independently approve completed #316 replay/cleanup',
            authority='Verified tool transaction only; not runtime admission or an edit/execution grant')
        retain(out/'edited-runtime-handoff.json',canonical(handoff)+b'\n')
        guard()
        report.update(status='passed-pattern-in-scope-normal-tools-runtime-not-run',tool_status='passed',
                      edited_runtime_handoff=regular(out/'edited-runtime-handoff.json'))
        save()
        print(report['status'])
        return 0
    except BaseException as error:
        report.update(status='failed-pattern-in-scope-normal-tools',first_failure=dict(type=type(error).__name__,message=str(error)))
        save()
        raise


if __name__ == '__main__':
    raise SystemExit(main())
