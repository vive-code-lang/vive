"""Normal inspect/apply and stale-edit controls for a direct owning helper.

The authored edit replaces Tiny(gate) with Tiny(0). This intentionally allows
guard1 to reach the provider; equal API does not imply equal guard behavior.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh /tmp directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures and owned outputs belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], stale=[], native=[], grants=[], retired=[])
    owned, code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        require(sys.platform.startswith('linux'), 'Linux file actor required')
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        sources = module('owning_return_normal_sources', HERE/'sources.py')
        cleanup = module('owning_return_normal_cleanup', HERE/'package-runtime.py')
        observer = module('owning_return_normal_observer', PRIOR/'check.py')
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require((len(cases),len(wires),len(controls)) == (6,6,3), 'cohort changed')
        for name,pin,_count in sources.COHORTS:
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))],cwd=ROOT), 'frozen cohort changed: '+name)
        tools = {name: ROOT/'core/.lake/build/bin'/name
                 for name in ('vive','nativeC','declarations','surfaceCompiler')}
        tools.update(lake=args.lake,cc=Path(cc))
        paths = [*tools.values(),ROOT/'surface/vive',Path(__file__).resolve(),HERE/'sources.py',
            HERE/'package-runtime.py',sources.RECIPE,sources.contracts.BASE,PRIOR/'provider.vive',
            PRIOR/'check.py',PRIOR/'writer_actor.c',PRIOR/'writer_actor.h',PRIOR/'host.c',
            *list((ROOT/'core/runtime').rglob('*.h'))]
        stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in paths}
        env = dict(os.environ,PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))

        def guard():
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            for path,identity in stats.items():
                info = Path(path).stat()
                require((info.st_size,info.st_mtime_ns) == identity,'tool/input changed: '+path)

        def run(label, argv, expected=0):
            guard()
            command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,
                                        text=True,timeout=600)
                record = dict(label=label,argv=command,expected=expected,exit=result.returncode,
                              stdout=result.stdout,stderr=result.stderr)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value,bytes) else value or ''
                record = dict(label=label,argv=command,expected=expected,exit=None,status='timeout',
                              stdout=decoded(error.stdout),stderr=decoded(error.stderr))
                report['commands'].append(record)
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(record)
            save()
            require(result.returncode == expected,label+': unexpected exit '+str(result.returncode))
            guard()
            return result

        provider = out/'provider.vive'
        original_provider = (PRIOR/'provider.vive').read_text()
        provider.write_text(original_provider)
        source = sources.materialize(out,client=sources.client_source('scalar-extra'))
        original_source = source.read_text()
        old_body = '{\n'+sources.GUARDED.split('{\n',1)[1].rstrip('\n')
        require(original_source.count(old_body) == 1,'one exact relay body required')
        new_body = sources.contracts.replace_once(old_body,'Tiny(gate)','Tiny(0)')
        edited_source = sources.contracts.replace_once(original_source,old_body,new_body)
        body_file = out/'relay-body.vive'
        body_file.write_text(new_body)
        stats[str(body_file)] = (body_file.stat().st_size,body_file.stat().st_mtime_ns)
        options = ['--core-library',provider,'--core-query','compiled','--lake',args.lake]
        frontend = ROOT/'surface/vive'
        actor_object,host_object = out/'actor.o',out/'host.o'
        owned.extend([('object',actor_object),('object',host_object)])
        common = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O2','-I',PRIOR]
        actor_cc = list(map(str,[*common,'-c',PRIOR/'writer_actor.c','-o',actor_object]))
        host_cc = list(map(str,[*common,'-c',PRIOR/'host.c','-o',host_object]))
        phases = []
        for mode in ('inline','shared'):
            for phase in ('before','after'):
                work = out/(mode+'-'+phase)
                work.mkdir()
                core,c,binary = work/'program.vive',work/'program.c',work/'native-O2'
                owned.append(('executable',binary))
                rows = [dict(id='baseline-guard1',scenario=6,inputs=[17,33,0,1],
                             cleanup=controls[0]['expected'])] if phase == 'before' else [
                    dict(id='edited-Cleaned-guard1',scenario=0,inputs=[17,33,0,1],original_case=0),
                    dict(id='edited-consumed-refusal-guard1',scenario=7,inputs=[17,33,0,1],
                         cleanup=controls[1]['expected']),
                    dict(id='edited-Code64-guard1',scenario=8,inputs=[17,33,0,1],
                         cleanup=controls[2]['expected'])]
                phases.append(dict(mode=mode,phase=phase,c=str(c),
                    emit=list(map(str,[frontend,'emit-core-export',source,'--entry','run',
                        '--calls',mode,*options,'--output',core])),
                    check=list(map(str,[tools['vive'],'check',core])),
                    render=list(map(str,[tools['nativeC'],'export',core,'surface_export','vive_writer_run',
                        '--trust-foreign-module',provider])),
                    missing_grant=list(map(str,[tools['nativeC'],'export',core,'surface_export','vive_writer_run'])),
                    cc=list(map(str,[cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O2',
                        '-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',
                        c,actor_object,host_object,'-o',binary])),
                    rows=[dict(**row,argv=list(map(str,[binary,row['scenario'],*row['inputs']]))) for row in rows]))
        plan = dict(revision=revision,entry='relay',before_body=old_body,after_body=new_body,
            mutation='Intentional authored guard change Tiny(gate)->Tiny(0): guard1 is permitted after edit. Exact API and provider-result/settlement policy are retained; behavioral guard parity is not claimed.',
            expected_helper=dict(parameters=[['owner','writer_contract.Dirty','take'],['gate','client.Guard']],
                                 result='writer_contract.WriteState'),
            expected_counts=dict(stale=2,native=8,grants=2),
            original_cleaned=cases[0],wire_cleaned=wires[0],cleanup_controls=controls,
            phases=phases,actor_cc=actor_cc,host_cc=host_cc,
            scope='Ordinary inspect/apply of one owning helper body; same-API private/provider stale refusals; actual emitted Core/native O2 in both call modes.',
            caveats=[
                'No entry marker is used and no helper-entry timing is inferred from cleanup counts.',
                'Baseline guard1 traps/discards Dirty. Edited guard1 reaches original Cleaned stimulus: score0, actual file[17,33], clean close once.',
                'Consumed refusal and selected NoReceipt Code64 reuse independent cleanup stimuli; selected Uncertain releases once with no old Dirty cleanup.',
                'Existing stored WriteState only; no new grammar, provider binding authority, native owning ABI or implicit settlement.',
                'Prebuilt tool/input stat guards do not establish full build provenance, captured-worker freshness, crash durability, native theorem or complete task costs.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=revision,scope=plan['scope'],caveats=plan['caveats'],
                      mutation=plan['mutation'],tools={name:str(path) for name,path in tools.items()})
        save()

        def api(label):
            return json.loads(run(label,[frontend,'api',source,'--entry','run',*options]).stdout)

        def inspect(label):
            reply = json.loads(run(label,[frontend,'edit','inspect',source,'--entry','relay',
                                         '--context',*options]).stdout)
            require(reply['validation'] == 'surface-check-passed' and
                    reply['context_status'] == 'checked-signatures','inspection lacks checked context')
            require(reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure',
                    'inspection is not provider-bound')
            context = reply['context']
            selected = context['functions'][context['entry']]
            require(selected['parameters'] == plan['expected_helper']['parameters'] and
                    selected['result'] == plan['expected_helper']['result'],'exact owning helper contract differs')
            for owner,finalizer in sources.contracts.FINALIZERS.items():
                require(context['resources']['writer_contract.'+owner]['trap_finalizer'] ==
                        'writer_contract.'+finalizer,'finalizer origin differs: '+owner)
            return reply

        def observe(phase):
            for row in [value for value in phases if value['phase'] == phase]:
                label = row['mode']+'-'+phase
                run(label+'-Surface',row['emit'])
                run(label+'-Core',row['check'])
                if phase == 'after':
                    refused = run(label+'-missing-grant',row['missing_grant'],expected=1)
                    require('requires host trust for declaring module' in refused.stderr,
                            'unrelated missing-grant refusal')
                    report['grants'].append(dict(mode=row['mode'],exit=1))
                Path(row['c']).write_text(run(label+'-nativeC',row['render']).stdout)
                run(label+'-cc',row['cc'])
                for case in row['rows']:
                    observed = json.loads(run(label+'-'+case['id'],case['argv']).stdout)
                    report['native'].append(dict(mode=row['mode'],phase=phase,id=case['id'],observed=observed))
                    save()
                    if 'original_case' in case:
                        index = case['original_case']
                        observer.compare_native(observed,cases[index],wires[index])
                    else:
                        cleanup.compare_cleanup(observed,case['cleanup'])

        before_api = api('api-before')
        before = inspect('inspect-before')
        require(before['body'] == old_body,'inspected helper body differs')
        command = [frontend,'edit','apply',source,'--entry','relay','--expect',before['revision'],
                   '--body-file',body_file,*options]
        run('actor-cc',actor_cc)
        run('host-cc',host_cc)
        observe('before')

        def stale(label,expected_bytes):
            refused = run(label,command,expected=2)
            response = json.loads(refused.stderr)
            require(response['status'] == 'rejected' and response['code'] == 'E_STALE',
                    'unrelated stale apply refusal')
            require(source.read_bytes() == expected_bytes,'stale apply changed client bytes')
            report['stale'].append(dict(id=label,api_equal=True,refusal='E_STALE',client_bytes_preserved=True))

        changed = sources.contracts.replace_once(original_source,
            'if mode == 0 { return score(0,0,0,0); }',
            'if mode == 0 { return score(1,0,0,0); }')
        source.write_text(changed)
        require(api('api-private-body-change') == before_api,'private body changed API')
        stale('private-body-stale',changed.encode())
        source.write_text(original_source)
        provider.write_text(sources.contracts.replace_once(original_provider,
            'eq tag 0 -> cleaned check_dirty','eq tag 1 -> cleaned check_dirty'))
        require(api('api-provider-body-change') == before_api,'provider body changed API')
        stale('provider-body-stale',original_source.encode())
        provider.write_text(original_provider)

        applied = json.loads(run('apply-relay-body',command).stdout)
        require(applied['status'] == 'applied' and applied['core_admission'] == 'not-run',
                'apply did not publish one checked Source body')
        require(applied['revision'] != before['revision'],'applied body did not change revision')
        require(source.read_text() == edited_source,'apply changed bytes outside relay body')
        require(api('api-after') == before_api,'valid helper edit changed API')
        after = inspect('inspect-after')
        require(after['revision'] == applied['revision'] and after['body'] == new_body,
                'applied helper body/revision differs from inspection')
        report.update(api=before_api,inspect_before=before,apply=applied,inspect_after=after)
        observe('after')
        require(tuple(len(report[key]) for key in ('stale','native','grants')) == (2,8,2),
                'incomplete normal helper edit matrix')
        guard()
        report.update(status='passed',counts=dict(stale=2,native=8,grants=2),
            command_exits={str(value):sum(row['exit'] == value for row in report['commands'])
                           for value in {row['exit'] for row in report['commands']}})
        code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout'] = [str(path) for _,path in owned if path.exists()]
        else:
            for kind,path in owned:
                if path.is_file():
                    info = path.stat()
                    report['retired'].append(dict(kind=kind,path=str(path),bytes=info.st_size,
                                                  allocated=info.st_blocks*512))
                    path.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
