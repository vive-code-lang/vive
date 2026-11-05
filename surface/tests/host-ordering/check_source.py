#!/usr/bin/env python3
"""Capture the frozen borrowed-host Source baseline before frontend changes.

Only two existing scalar identifier controls should check successfully. Current
host-form refusals record actual diagnostics; they do not qualify the proposed
Source outcomes, host authority rules, target refusals or runtime behavior.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT/'core'
SOURCE_FREEZE = '062c7bfb846537c8f4d7c13666584d65e45c7fb6'
LEGACY = {'existing-domain-named-host','existing-function-named-host'}
DEPENDENCIES = ('core','surface/compiler','surface/tools','surface/vive',
    'surface/tests/cross_layer/processes.py','surface/tests/host-ordering/check_source.py',
    'surface/tests/host-ordering/source-plan.json','surface/tests/host-ordering/provider.vive',
    'surface/tests/host-ordering/capture.vive')
sys.path.insert(0,str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(condition,message):
    if not condition:
        raise RuntimeError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True) == json.dumps(expected,sort_keys=True),message)


def decode(text):
    def fields(pairs):
        result = {}
        for key,value in pairs:
            require(key not in result,'duplicate JSON field '+key)
            result[key] = value
        return result
    return json.loads(text,object_pairs_hook=fields)


def unique(rows,key,label):
    result = {}
    for row in rows:
        identity = key(row)
        require(identity not in result,'duplicate '+label+': '+str(identity))
        result[identity] = row
    return result


def git_read(*argv):
    """Read immutable Git evidence when validating a retained receipt."""
    result = run_process(['git',*argv],cwd=ROOT,timeout=30)
    require(result.returncode == 0 and not result.stderr,'cannot read pinned Git evidence: '+result.stderr)
    return result.stdout


@lru_cache(maxsize=3)
def frozen_text(path):
    require(path in ('surface/tests/host-ordering/source-plan.json',
                     'surface/tests/host-ordering/provider.vive','core/bench/defradb-ordering/host.vive'),
            'unreviewed provider blob')
    return git_read('show',SOURCE_FREEZE+':'+path)


def git_obligations(data,cases):
    """The receiver's complete ordered guard program, independent of its rows."""
    for field in ('requested_source_freeze','requested_tool_revision'):
        require(type(data[field]) is str and re.fullmatch('[0-9a-f]{7,40}',data[field]) is not None,
                'request an immutable commit or hexadecimal abbreviation')
    same(git_read('rev-parse','--verify',data['source_revision']+'^{commit}').strip(),data['source_revision'],
         'Source revision is not an actual commit')
    same(git_read('rev-parse','--verify',data['requested_source_freeze']+'^{commit}').strip(),SOURCE_FREEZE,
         'requested Source freeze resolves elsewhere')
    same(git_read('rev-parse','--verify',data['requested_tool_revision']+'^{commit}').strip(),data['core_tools_built_from'],
         'requested tool revision resolves elsewhere')
    same(git_read('diff',data['core_tools_built_from'],data['source_revision'],'--','core'),'','actual Core build tree differs')
    relative = data['artifacts_relative']
    require(type(relative) is str,'artifact-relative path must be a string')
    path = Path(relative)
    require(not path.is_absolute() and path.as_posix() == relative and
            len(path.parts)>1 and path.parts[0] == '.local' and '..' not in path.parts,
            'invalid isolated artifact-relative path')
    head = (['rev-parse','HEAD'],data['source_revision']+'\n')
    status = (['status','--porcelain','--',*DEPENDENCIES],'')
    result = [head,(['rev-parse',data['requested_source_freeze']],SOURCE_FREEZE+'\n'),
        (['rev-parse',data['requested_tool_revision']],data['core_tools_built_from']+'\n'),head,status,
        (['diff',data['core_tools_built_from'],data['source_revision'],'--','core'],''),
        (['check-ignore',relative],relative+'\n'),
        (['show',SOURCE_FREEZE+':surface/tests/host-ordering/source-plan.json'],
         frozen_text('surface/tests/host-ordering/source-plan.json'))]
    for _ in cases:
        result += [head,status,head,status]
    result += [head,status]
    require(len(result) == 174,'changed Git guard program')
    return result


def validate_plan(plan):
    same(plan['format'],'host-ordering-source-plan-1','wrong Source cohort')
    cases = unique(plan['cases'],lambda case:case['id'],'Source case')
    require(len(cases) == 41 and LEGACY <= set(cases),'changed baseline cohort')
    require(len(plan['authority_controls']) == 13,'changed authority proposal count')
    unique(plan['authority_controls'],lambda row:row['id'],'authority proposal')
    same({key:value for key,value in plan['providers'].items() if value is not None},
         dict(ordering=dict(source='core/bench/defradb-ordering/host.vive'),
              controls=dict(source='surface/tests/host-ordering/provider.vive')),'changed provider identities')
    for identity,case in cases.items():
        require(case['provider'] in ('ordering','controls',None),'unknown Source provider')
        require(case['entry'] == 'run' and 'source.vive' in case['files'],'changed selected Source root')
        for name,text in case['files'].items():
            path = Path(name)
            require(type(text) is str and not path.is_absolute() and '..' not in path.parts and
                    name == path.as_posix() and bool(path.parts),'invalid isolated Source filename')
        if identity in LEGACY:
            require(case['provider'] is None and case['preserve_existing_api'] is True and
                    case['expected_profile'] == 'scalar-0','legacy scalar control changed')
    return cases


def legacy_api(identity):
    require(identity in LEGACY,'not a legacy scalar baseline')
    domain = 'host' if identity == 'existing-domain-named-host' else 'N'
    module = 'scalar_host_name' if domain == 'host' else 'scalar_host_function'
    return dict(profile='scalar-0',module=module,domains={domain:[0,9]},
                functions={'run':dict(parameters=[['value',domain]],result=domain)})


def check_provider_schema(interface,plan):
    nominals = unique(interface['nominals'],lambda row:row['name'],'provider nominal')
    for wanted in plan['host_schema']:
        require(wanted['name'] in nominals,'missing public host schema')
        actual = nominals[wanted['name']]
        require(type(actual.get('hostView')) is bool and actual['hostView'] is True,
                'provider query lacks exact checked hostView authority')
        expected_fields = [dict(name=field['name'],ty=field['type']) for field in wanted['fields']]
        same(actual['fields'],expected_fields,'public host field order/kinds differ from frozen schema')
    return True


def validate_report(data,plan):
    """Check complete baseline receipts; no candidate diagnosis is calibrated here."""
    cases = validate_plan(plan)
    require(data['status'] == 'passed-preimplementation-Source-baseline-only' and data['phase'] == 'baseline',
            'not a passing preimplementation baseline')
    require(data['source_freeze'] == SOURCE_FREEZE,'wrong Source freeze')
    for field in ('source_revision','core_tools_built_from'):
        require(type(data[field]) is str and re.fullmatch('[0-9a-f]{40}',data[field]) is not None,
                'non-immutable baseline revision')
    require(data['source_runtime_execution'] is False and data['native_execution'] is False,
            'baseline falsely includes runtime execution')
    require(data['emission_qualification'] == data['target_qualification'] == 'not-run' and
            data['candidate_execution'].startswith('not-run') and data['metadata_authority_controls'].startswith('not-run'),
            'syntax baseline overstates a separate qualification')
    same([data[k] for k in ('provider_admissions','provider_snapshots','source_checks','source_apis','checked','rejected')],
         [2,4,41,41,2,39],'baseline counters differ')
    commands = unique(data['commands'],lambda row:row['label'],'baseline command')
    expected = {'lean-version':0}
    for provider in ('ordering','controls'):
        expected[provider+'-admit'] = 0
        expected[provider+'-snapshot-before'] = 0
        expected[provider+'-snapshot-after'] = 0
    for identity in cases:
        for operation in ('check','api'):
            expected[identity+'-'+operation] = 0 if identity in LEGACY else 2
    require(len(commands) == len(expected) == 89 and set(commands) == set(expected),'missing/extra baseline commands')
    bookkeeping,obligations = data['git_commands'],git_obligations(data,cases)
    require(len(bookkeeping) == len(obligations),'missing guarded Git receipts')
    for index,(row,(argv,stdout)) in enumerate(zip(bookkeeping,obligations)):
        require(type(row.get('argv')) is list and bool(row['argv']) and row['argv'][0] == 'git' and
                all(type(arg) is str for arg in row['argv']) and type(row.get('stdout')) is str and
                type(row.get('stderr')) is str and not row['stderr'] and 'outcome' not in row and
                type(row.get('returncode')) is int and row['returncode'] == 0,'invalid Git guard receipt')
        same(row['label'],'git-'+str(index),'wrong Git guard order/identity')
        same(row['argv'],['git',*argv],'wrong guarded Git operation')
        same(row['stdout'],stdout,'wrong guarded Git result')
    same(decode(frozen_text('surface/tests/host-ordering/source-plan.json')),plan,'Git Source freeze differs from plan')
    for label,code in expected.items():
        command = commands[label]
        require(type(command.get('argv')) is list and bool(command['argv']) and
                all(type(arg) is str for arg in command['argv']) and
                type(command.get('stdout')) is str and type(command.get('stderr')) is str,
                'malformed command arguments/streams')
        require('outcome' not in command and type(command.get('returncode')) is int and
                command['returncode'] == code,'failed/unfinished baseline command '+label)
        require(not command['stderr'] if code == 0 else not command['stdout'],'wrong baseline output stream')
        if label.endswith('-admit'):
            require(command['stdout'].startswith('checked '),'missing checked provider admission')
    lake = commands['lean-version']['argv'][0]
    require(bool(lake.strip()),'empty Core tool executable')
    same(commands['lean-version']['argv'],[lake,'env','lean','--version'],'wrong Lean version command')
    python = commands[next(iter(cases))+'-check']['argv'][0]
    require(bool(python.strip()),'empty Source interpreter executable')
    for identity,case in cases.items():
        provider = case['provider']
        options = (['--core-library','$VIVE_ROOT/'+plan['providers'][provider]['source'],
                    '--core-query','compiled','--lake',lake] if provider else [])
        for operation in ('check','api'):
            argv = [python,'$VIVE_ROOT/surface/vive',operation,'$RUN_ROOT/'+identity+'/source.vive']
            if operation == 'api':
                argv += ['--entry',case['entry']]
            same(commands[identity+'-'+operation]['argv'],[*argv,*options],'wrong public Source CLI invocation')
    records = unique(data['cases'],lambda row:row['id'],'baseline case')
    same(sorted(records),sorted(cases),'missing baseline Source case')
    for identity,case in cases.items():
        record = records[identity]
        same(record['files'],case['files'],'changed frozen Source text')
        same(record['provider'],case['provider'],'changed Source provider binding')
        same(record['candidate'],case['candidate'],'candidate expectations changed during baseline')
        wanted = 'checked' if identity in LEGACY else 'rejected'
        same(record['baseline_expected'],wanted,'wrong independently selected baseline policy')
        for operation in ('check','api'):
            command = commands[identity+'-'+operation]
            actual = decode(command['stdout' if wanted == 'checked' else 'stderr'])
            same(actual,record[operation],'command/summary mismatch')
            if wanted == 'rejected':
                require(actual['status'] == 'rejected' and type(actual['diagnostic']['code']) is str and
                        bool(actual['diagnostic']['code']),'missing actual Source refusal diagnosis')
                same(record['diagnostic_codes'][operation],actual['diagnostic']['code'],'diagnostic summary differs')
        if wanted == 'checked':
            same(record['check']['status'],'checked','legacy Source check refused')
            require(record['check']['profile'] == 'scalar-0' and record['check']['core_admission'] == 'not-run',
                    'legacy check overstates its boundary')
            api = record['api']
            same({key:value for key,value in api.items() if key != 'fingerprint'},legacy_api(identity),
                 'legacy scalar API differs from independent Source contract')
            require(re.fullmatch('[0-9a-f]{64}',api['fingerprint']) is not None,'missing legacy API fingerprint')
    snapshots = unique(data['providers'],lambda row:row['id'],'provider binding')
    same(sorted(snapshots),['controls','ordering'],'missing baseline provider')
    for identity,record in snapshots.items():
        source = '$VIVE_ROOT/'+plan['providers'][identity]['source']
        same(record['path'],source,'wrong provider binding identity')
        same(commands[identity+'-admit']['argv'],['$VIVE_ROOT/core/.lake/build/bin/vive','check',source],
             'wrong Core admission input')
        same(record['before'],record['after'],'provider identity/checked source changed during baseline')
        for phase in ('before','after'):
            same(commands[identity+'-snapshot-'+phase]['argv'],
                 ['$VIVE_ROOT/core/.lake/build/bin/declarations','--snapshot',source],'wrong checked snapshot invocation')
            snapshot = decode(commands[identity+'-snapshot-'+phase]['stdout'])
            same(snapshot,record[phase],'snapshot command/summary mismatch')
            require(type(snapshot['version']) is int and snapshot['version'] == 1 and snapshot['entry'] == source,
                    'wrong checked provider snapshot identity')
            rows = snapshot['sources']
            require(type(rows) is list and all(type(row) is list and len(row) == 2 and
                    all(type(value) is str for value in row) for row in rows),'malformed source closure')
            unique(rows,lambda row:row[0],'checked source')
            paths = ['core/bench/defradb-ordering/host.vive']
            if identity == 'controls':
                paths.insert(0,'surface/tests/host-ordering/provider.vive')
            same(rows,[['$VIVE_ROOT/'+path,frozen_text(path)] for path in paths],
                 'checked source text/order differs from frozen Git blobs')
            check_provider_schema(snapshot['interface'],plan)
    return dict(cases=41,checked=2,rejected=39,commands=89,provider_admissions=2,
                snapshots=4,Source_runtime=False,native=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-freeze',default=SOURCE_FREEZE)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args = parser.parse_args()
    for request in (args.source_freeze,args.core_tools_built_from):
        require(re.fullmatch('[0-9a-f]{7,40}',request) is not None,'use an immutable hexadecimal revision')
    out,lake = args.artifacts.resolve(),args.lake.resolve()
    require(out.is_relative_to(ROOT/'.local') and out != ROOT/'.local','use an isolated ignored .local directory')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',phase='baseline',commands=[],git_commands=[],providers=[],cases=[],
        requested_source_freeze=args.source_freeze,requested_tool_revision=args.core_tools_built_from,
        artifacts_relative=out.relative_to(ROOT).as_posix(),
        provider_admissions=0,provider_snapshots=0,source_checks=0,source_apis=0,checked=0,rejected=0,
        source_runtime_execution=False,native_execution=False,emission_qualification='not-run',
        target_qualification='not-run',metadata_authority_controls='not-run; thirteen proposed synthetic/authority controls remain separate',
        limits='Preimplementation public Source check/API baseline only. Source refusals do not qualify candidate '
               'host access,field guards,Core emission,native targets,editor freshness or runtime behavior.')

    def norm(value):
        return str(value).replace(str(out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')

    def normalized(value):
        return decode(norm(json.dumps(value)))

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report,indent=2))+'\n'); path.replace(out/'report.json')

    def command(label,argv,code=0,cwd=ROOT,bookkeeping=False):
        collection = report['git_commands' if bookkeeping else 'commands']
        try:
            result = run_process(argv,cwd=cwd,timeout=30 if bookkeeping else 180)
        except BaseException as error:
            collection.append(dict(label=label,argv=list(map(norm,argv)),outcome=type(error).__name__,
                stdout=norm(getattr(error,'stdout','') or ''),stderr=norm(getattr(error,'stderr','') or '')))
            save(); raise
        collection.append(dict(label=label,argv=list(map(norm,argv)),returncode=result.returncode,
                               stdout=norm(result.stdout),stderr=norm(result.stderr))); save()
        require(result.returncode == code,label+': '+str(result.returncode)+' '+result.stderr[-1800:])
        require(not result.stderr if code == 0 else not result.stdout,label+': wrong output stream')
        return result.stdout if code == 0 else result.stderr

    def git_text(*argv):
        return command('git-'+str(len(report['git_commands'])),['git',*argv],bookkeeping=True)

    def git(*argv):
        return git_text(*argv).strip()

    def unchanged():
        require(git('rev-parse','HEAD') == report['source_revision'],'HEAD changed during Source baseline')
        require(not git('status','--porcelain','--',*DEPENDENCIES),'guarded Source/provider/tool input dirty')

    def snapshot(identity,path,phase,plan):
        result = decode(command(identity+'-snapshot-'+phase,[CORE/'.lake/build/bin/declarations','--snapshot',path]))
        require(type(result['version']) is int and result['version'] == 1 and
                Path(result['entry']).resolve() == path,'unexpected checked snapshot root')
        rows = result['sources']
        require(type(rows) is list and all(type(row) is list and len(row) == 2 and
                all(type(value) is str for value in row) for row in rows),'malformed checked source closure')
        sources = unique(rows,lambda row:str(Path(row[0]).resolve()),'canonical provider source')
        expected_paths = {str((CORE/'bench/defradb-ordering/host.vive').resolve())}
        if identity == 'controls':
            expected_paths.add(str((HERE/'provider.vive').resolve()))
        same(sorted(sources),sorted(expected_paths),'provider loaded unexpected sources')
        for name,row in sources.items():
            same(Path(name).read_text(),row[1],'checked snapshot differs from actual guarded provider text')
        check_provider_schema(result['interface'],plan)
        report['provider_snapshots'] += 1
        return result

    save()
    try:
        report.update(source_revision=git('rev-parse','HEAD'),source_freeze=git('rev-parse',args.source_freeze),
                      core_tools_built_from=git('rev-parse',args.core_tools_built_from))
        same(report['source_freeze'],SOURCE_FREEZE,'baseline must use the reviewed frozen Source cohort')
        unchanged(); require(not git('diff',report['core_tools_built_from'],report['source_revision'],'--','core'),
                             'Core differs from recorded actual tool build')
        require(bool(git('check-ignore',str(out.relative_to(ROOT)))),'baseline artifacts are not ignored')
        path = HERE/'source-plan.json'
        same(git_text('show',SOURCE_FREEZE+':'+path.relative_to(ROOT).as_posix()),path.read_text(),
             'changed frozen Source plan')
        plan = decode(path.read_text()); cases = validate_plan(plan)
        report['candidate_execution'] = 'not-run; candidate expectations retained unchanged'
        report['authority_requirements'] = plan['host_authority']
        command('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        bindings = {}
        for identity,spec in plan['providers'].items():
            if spec is None:
                continue
            provider = (ROOT/spec['source']).resolve()
            require(command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',provider]).startswith('checked '),
                    'provider did not pass actual Core checking')
            report['provider_admissions'] += 1
            before = snapshot(identity,provider,'before',plan)
            bindings[identity] = dict(path=provider,before=before)
            report['providers'].append(dict(id=identity,path=norm(provider),before=normalized(before)))
        for identity,case in cases.items():
            unchanged()
            directory = out/identity; directory.mkdir()
            for name,text in case['files'].items():
                target = directory/name
                require(target.resolve().is_relative_to(directory),'Source import filename escapes isolated case')
                target.parent.mkdir(parents=True,exist_ok=True); target.write_text(text)
            source = directory/'source.vive'
            modes = {name:(directory/name).stat().st_mode & 0o777 for name in case['files']}
            binding = bindings.get(case['provider'])
            options = ['--core-library',binding['path'],'--core-query','compiled','--lake',lake] if binding else []
            checked = identity in LEGACY
            record = dict(id=identity,files=case['files'],entry=case['entry'],provider=case['provider'],
                provider_entry=norm(binding['path']) if binding else None,candidate=case['candidate'],
                baseline_expected='checked' if checked else 'rejected',diagnostic_codes={})
            report['cases'].append(record)
            for operation in ('check','api'):
                argv = [sys.executable,ROOT/'surface/vive',operation,source]
                if operation == 'api':
                    argv += ['--entry',case['entry']]
                answer = decode(command(identity+'-'+operation,[*argv,*options],code=0 if checked else 2))
                record[operation] = normalized(answer)
                report['source_checks' if operation == 'check' else 'source_apis'] += 1
                if not checked:
                    require(answer['status'] == 'rejected' and type(answer['diagnostic']['code']) is str and
                            bool(answer['diagnostic']['code']),'missing actual baseline Source refusal')
                    record['diagnostic_codes'][operation] = answer['diagnostic']['code']
                for name,text in case['files'].items():
                    target = directory/name
                    require(not target.is_symlink() and target.read_text() == text and
                            target.stat().st_mode & 0o777 == modes[name],'Source CLI altered a frozen input')
            report['checked' if checked else 'rejected'] += 1
            unchanged(); save()
        for identity,binding in bindings.items():
            after = snapshot(identity,binding['path'],'after',plan)
            same(after,binding['before'],'provider/source identity changed during Source baseline')
            next(row for row in report['providers'] if row['id'] == identity)['after'] = normalized(after)
        unchanged(); report['status'] = 'passed-preimplementation-Source-baseline-only'
        report['validated'] = validate_report(report,plan); save()
        print('PASS:41 Source checks/APIs;2 legacy scalar controls/39 actual refusals;no candidate/runtime execution')
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print('FAIL:',error,file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
