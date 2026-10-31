#!/usr/bin/env python3
"""Retain the actual prechange public CLI boundary for proposed marked loops."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
controls=importlib.import_module('surface.tests.resources.failure-scope.loops.controls')
PROVIDER=HERE.parents[2]/'loops/provider.vive'


def negative(identifier):
    text=controls.scope_source('keep','baseline');files={}
    if identifier=='marker-inside-loop':
        text=text.replace('  using keep h:=open_reader();\n','',1).replace('  while i<limit && ready(value,mode) {',
            '  while i<limit && ready(value,mode) { using keep h:=open_reader();',1)
    elif identifier=='two-markers-in-loop-function':text=text.replace('  i:Count:=0;','  using keep extra:=open_reader();\n  i:Count:=0;',1)
    elif identifier=='public-resource':text=text.replace('resource Reader using','pub resource Reader using')
    elif identifier=='incoming-owner':text=text.replace('pub run(limit:Count','run(edit parent:Reader,limit:Count')
    elif identifier=='root-import-with-marker-loop':
        text=text.replace('module reader_scope_loop;','module reader_scope_loop; import helper as h;').replace('\ndomain ','\npub domain ')
        files['helper.vive']='module helper;pub ping()->Bool{return true;}'
    elif identifier=='imported-marker-loop':
        files['worker.vive']=text.replace('module reader_scope_loop;','module worker;').replace('\ndomain ','\npub domain ')
        text='module client;import worker as w;pub idle()->Bool{return true;}'
    elif identifier.startswith('consumed-before-'):
        edge=identifier.removeprefix('consumed-before-');start=text.index('  while i<limit');end=text.index('\n  done:=close_reader(h)?;',start)
        body={'back-edge':'i=i+1; done:=close_reader(h);','break':'done:=close_reader(h); break;',
            'continue':'done:=close_reader(h); continue;'}[edge]
        text=text[:start]+'  while i<limit {'+body+'}'+text[end:]
    elif identifier=='successful-abandonment':text=text.replace('  done:=close_reader(h)?;\n  return Ok(total);','  return Ok(total);',1)
    elif identifier=='nested-propagation':text=text.replace('v:=read_reader(h)?;','v:=Byte(read_reader(h)?);')
    else:
        assert identifier=='mixed-policies'
        text=text.replace('  i:Count:=0;','  using replace extra:=open_reader();\n  i:Count:=0;',1)
    return text,files


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--phase',choices=('closed','normal'),default='closed')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','surface/compiler','surface/tools',str(HERE.parent.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    manifest=json.loads((HERE/'cases.json').read_text());lake=args.lake.absolute()
    data=dict(status='running',route='normal-loop-prechange-closed-v1',source_revision=pin,source_dirty=False,
        proposal='fcf17d09',normal_admission=False,commands=[],sources=[],output_publications=0,
        refusals=0,recoverable_inspections=0)
    if args.phase=='normal':data.update(route='normal-loop-public-tools-v1',normal_admission=True,admitted_operations=0)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def refuse(label,argv,files,outputs=(),inspection=False,accept=False,code='S_SCOPE'):
        before={p:p.read_bytes() for p in files}
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=60)
        data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        if accept:
            assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
            if outputs:
                assert not result.stdout and all(p.is_file() for p in outputs)
                mapping=json.loads(outputs[1].read_text());assert mapping['source']==files[0].name and mapping['mappings']
                data['output_publications']+=len(outputs)
            else:
                reply=json.loads(result.stdout)
                if inspection:assert reply['validation']=='surface-check-passed' and reply['core_admission']=='not-run'
                elif label.endswith('-context'):
                    assert reply['validation']=='surface-check-passed' and reply['public_admission'] is True and reply['experimental'] is False
                    assert 'using ' in reply['functions'][reply['entry']]['body']
                elif label.endswith('-check'):assert reply['status']=='checked'
                else:
                    assert reply['profile']=='scalar-0' and len(reply['functions'])==1
                    assert reply['domains']==dict(Byte=[0,63],Code=[0,63],Count=[0,3],Mode=[0,5],Total=[0,255])
            data['admitted_operations']+=1
        elif inspection:
            assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
            reply=json.loads(result.stdout)
            assert reply['validation']=='surface-check-failed' and reply['diagnostic']['code']=='S_SCOPE'
            assert reply['core_admission']=='not-run' and reply['revision_scope']=='surface-source-graph-and-core-provider-closure'
            assert reply['body'] and reply['revision'] and reply['provider_revision'];data['recoverable_inspections']+=1
        else:
            assert result.returncode==2 and not result.stdout and 'Traceback' not in result.stderr,(label,result.stdout,result.stderr)
            assert json.loads(result.stderr)['diagnostic']['code']==code;data['refusals']+=1
        assert all(p.read_bytes()==body for p,body in before.items())
        if not accept:assert all(not p.exists() for p in outputs)
    save()
    try:
        for family in manifest['positive_families']:
            for policy in family['policies']:
                key=family['id']+'-'+policy;directory=out/key;directory.mkdir();source=directory/'input.vive'
                text=controls.scope_source(policy,family['suite']);source.write_text(text)
                data['sources'].append(dict(id=key,source=text,files={},kind='future-positive'))
                for entry in family['entries']:
                    label=key+'-'+entry;common=['--core-library',PROVIDER,'--core-query','compiled','--lake',lake]
                    for action,argv in [('check',['check',source]),('api',['api',source,'--entry',entry]),
                        ('context',['context',source,'--entry',entry]),('inspect',['edit','inspect',source,'--entry',entry])]:
                        invocation=([sys.executable,ROOT/'surface/tools/context.py',*argv[1:]] if action=='context'
                            else [ROOT/'surface/vive',*argv])
                        refuse(label+'-'+action,[*invocation,*common],[source],inspection=action=='inspect',accept=args.phase=='normal')
                    for calls in ('inline','shared'):
                        product=directory/(entry+'-'+calls+'.vive');mapping=product.with_suffix('.map.json')
                        refuse(label+'-'+calls,[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',calls,
                            '--output',product,'--map',mapping,*common],[source],(product,mapping),accept=args.phase=='normal')
        for case in manifest['refusals']:
            key=case['id'];directory=out/key;directory.mkdir();source=directory/'input.vive';text,extra=negative(key);source.write_text(text)
            files=[source]
            for name,body in extra.items():path=directory/name;path.write_text(body);files.append(path)
            data['sources'].append(dict(id=key,source=text,files=extra,kind='future-refusal',future_code=case['code']))
            common=['--core-library',PROVIDER,'--core-query','compiled','--lake',lake]
            code=case['code'] if args.phase=='normal' else 'S_SCOPE'
            refuse(key+'-check',[ROOT/'surface/vive','check',source,*common],files,code=code)
            for calls in ('inline','shared'):
                product=directory/(calls+'.vive');mapping=product.with_suffix('.map.json')
                refuse(key+'-'+calls,[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls',calls,
                    '--output',product,'--map',mapping,*common],files,(product,mapping),code=code)
        assert len(data['commands'])==96 and len(data['sources'])==20
        if args.phase=='closed':assert data['refusals']==86 and data['recoverable_inspections']==10 and data['output_publications']==0
        else:assert data['refusals']==36 and data['recoverable_inspections']==0 and data['admitted_operations']==60 and data['output_publications']==40
        data['status']='passed';save();print('PASS:96 actual tool operations,20 source groups; '+args.phase)
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
