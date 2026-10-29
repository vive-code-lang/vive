#!/usr/bin/env python3
"""Qualify normal public tools; --closed checks the pre-admission boundary only."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[6]
CORE=ROOT/'core'


def main():
    if not __debug__:raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--closed',action='store_true',help='verify rejection before public admission; never a positive qualification')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert revision==tools,'qualify matching source and tools'
    status=['git','status','--porcelain','--','surface/compiler','surface/tools',
            'surface/tests/operations/settlement','surface/tests/operations/composition','core']
    assert not subprocess.check_output(status,cwd=ROOT,text=True).strip(),'commit qualification sources first'
    corpus=json.loads((HERE/'public-cases.json').read_text())
    base=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
    report=dict(status='running',source_revision=revision,core_tools_built_from=tools,
                working_changes=[],route='normal public CLI',public_admission=False,
                phase='closed-boundary' if args.closed else 'admission',commands=[],cases=[],boundaries=[])

    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')

    def run(label,argv,expected=0,decode=True):
        proc=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        report['commands'].append(dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=proc.returncode,
                                       stdout=norm(proc.stdout),stderr=norm(proc.stderr)))
        save();assert proc.returncode==expected,(label,proc.returncode,proc.stderr)
        assert not (proc.stderr if expected==0 else proc.stdout),(label,proc.stderr)
        value=proc.stdout if expected==0 else proc.stderr
        return json.loads(value) if decode else value

    def command(action,path,provider,*extra):
        return [ROOT/'surface/vive',action,path,*extra,'--core-library',provider,'--core-query','compiled','--lake',lake]

    save()
    try:
        for case in corpus['positive']:
            directory=out/case['id'];directory.mkdir()
            source=(HERE/case['source']).read_text()
            path=directory/'client.vive';path.write_text(source)
            provider=directory/'protocol.vive';helper=''
            if case['helper']=='choice':helper=json.loads((HERE/'cases.json').read_text())['helper']
            elif case['helper']:helper=(HERE/corpus['helpers'][case['helper']]).read_text()
            provider.write_text(base+'\n'+helper)
            # Query the actual provider even in closed mode, distinguishing valid
            # providers from an unrelated setup failure or invalid helper.
            interface=run(case['id']+'-provider',[ROOT/'surface/vive','core-api',provider,
                '--core-query','compiled','--lake',lake])
            assert interface['procedures']
            if args.closed:
                failure=run(case['id']+'-closed',command('check',path,provider),2)
                assert failure['diagnostic']['code']=='S_BODY_SCOPE'
                report['cases'].append(dict(id=case['id'],diagnostic=failure['diagnostic']))
                continue
            checked=run(case['id']+'-check',command('check',path,provider))
            assert checked['private_unit_profile']==corpus['profile'] and checked['core_admission']=='not-run'
            assert run(case['id']+'-api',command('api',path,provider))['functions']=={}
            unit=directory/'unit.vive';mapping=directory/'map.json'
            assert run(case['id']+'-emit',command('emit-core-unit',path,provider,'--entry','finish',
                '--output',unit,'--map',mapping),decode=False)==''
            run(case['id']+'-core',[CORE/'.lake/build/bin/vive','check',unit],decode=False)
            contexts={}
            for mode in corpus['tools']['context']:
                context=run(case['id']+'-context-'+mode,[sys.executable,ROOT/'surface/tools/context.py',path,
                    '--entry','finish','--format',mode,'--core-library',provider,'--lake',lake])
                contract=context.get('functions',context.get('operation_contracts'))['finish']
                assert not contract['public'] and not contract.get('experimental',False)
                assert contract['admission']==corpus['profile']
                assert contract['body']=='private operation continuations'
                assert contract['bound_literals']==case['literals']
                assert contract['result_fields']==case['result_fields']
                assert contract['identity_forwarded_exits']==case['identity']
                for edge in ('entry','ok','err'):
                    assert [f['name'] for f in contract['roles'] if f[edge]]==case[edge]
                assert contract['ordinary_exits']=={edge:case[edge] for edge in ('ok','err')}
                assert context['boundaries']['core_admission']=='not-run'
                assert 'libraries unbound' in context['boundaries']['revision']
                contexts[mode]=contract
            assert contexts['structured']==contexts['source']==contexts['auto']
            maps=json.loads(mapping.read_text())['mappings']
            assert [r['core_line'] for r in maps]==list(range(4,len(unit.read_text().splitlines())+1))
            assert all(r['source']=='client.vive' and r['line']>0 and r['column']>0 for r in maps)
            report['cases'].append(dict(id=case['id'],contract=contexts['structured'],source_map=maps))
        if not args.closed:
            directory=out/'inferred';path=directory/'client.vive';provider=directory/'protocol.vive'
            for action in ('api','emit-core','emit-core-export','run','build','emit-core-unit'):
                entry='missing' if action=='emit-core-unit' else 'finish'
                destination=out/'forbidden.vive'
                extra=['--output',destination] if action in ('emit-core-export','emit-core-unit','build') else []
                failure=run('tool-'+action,command(action,path,provider,'--entry',entry,*extra),2)
                assert failure['diagnostic']['code']==('S_OPERATION' if action=='emit-core-unit' else 'S_ENTRY')
                assert not destination.exists()
                report['boundaries'].append(dict(tool=action,diagnostic=failure['diagnostic']))
            failure=run('tool-shared-export',command('emit-core-export',path,provider,'--entry','finish',
                '--calls','shared','--output',out/'forbidden-shared.vive'),2)
            assert failure['diagnostic']['code']=='S_ENTRY' and not (out/'forbidden-shared.vive').exists()
            report['boundaries'].append(dict(tool='emit-core-export-shared',diagnostic=failure['diagnostic']))
            imported=out/'imported';imported.mkdir()
            (imported/'settlement.vive').write_text(path.read_text())
            root=imported/'root.vive'
            root.write_text('module root; import settlement as s; pub main()->Bool { return true; }')
            failure=run('tool-import-unit',command('check',root,provider),2)
            assert failure['diagnostic']['code']=='S_OPERATION'
            report['boundaries'].append(dict(tool='import-unit',diagnostic=failure['diagnostic']))
            failure=run('tool-scalar-edit',[sys.executable,ROOT/'surface/tools/edit.py','inspect',path,
                '--entry','finish'],2)
            assert failure['code']=='E_ENTRY'
            report['boundaries'].append(dict(tool='scalar-body-edit',code=failure['code']))
            # Preserve the old public qualification as an actual independent run.
            run('legacy-public',[sys.executable,ROOT/'surface/tests/operations/composition/public_check.py',
                '--lake',lake,'--artifacts',out/'legacy'],decode=False)
            legacy=json.loads((out/'legacy/report.json').read_text())
            assert legacy['status']=='passed' and not legacy['working_changes']
            assert legacy['source_revision']==revision
            assert len(legacy['positive'])==5 and len(legacy['negative'])==26 and len(legacy['boundaries'])==18
            report['legacy']=legacy
        assert not subprocess.check_output(status,cwd=ROOT,text=True).strip()
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
        report.update(status='closed-confirmed' if args.closed else 'passed',public_admission=not args.closed,
            limits='Normal public source/context/Core receipts only; separate independent native receivers are required.')
        save();print('PASS: '+('seven new sources remain closed; no admission claim' if args.closed else
                              'seven normal public sources plus preserved legacy and closed host routes'))
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
