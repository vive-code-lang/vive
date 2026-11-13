"""Replay frozen Words window aliases through actual Core/Reference/native.

Only existing numerical tapes/Core answers are reused; no Core baseline rerun.
Prebuilt Core tools and active Lean cache are captured, never rebuilt here.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from observer import observer

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
CORE=ROOT/'core'
P=argparse.ArgumentParser(description=__doc__);P.add_argument('out');P.add_argument('--head',required=True)
ARGS=P.parse_args();OUT=Path(ARGS.out);OUT.mkdir(parents=True,exist_ok=False)
LAKE=ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake'
TOOLS={n:CORE/'.lake/build/bin'/n for n in ['vive','nativeC','declarations']}
TOOLS.update(lake=LAKE,cc=Path(shutil.which('cc')).resolve())
def require(ok,why):
    if not ok: raise ValueError(why)
def identity(p):
    data=p.read_bytes();s=p.stat()
    return dict(path=str(p.resolve()),sha256=hashlib.sha256(data).hexdigest(),size=len(data),mtime_ns=s.st_mtime_ns)
def head():return subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
FROZEN={str(p.relative_to(ROOT)):identity(p) for p in HERE.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
COMPILER={str(p.relative_to(ROOT)):identity(p) for p in (ROOT/'surface/compiler').glob('*.py')}
R=dict(status='running',phase='source',head=ARGS.head,tools_before={k:identity(v) for k,v in TOOLS.items()},
       inputs_before=FROZEN,compiler_before=COMPILER,commands=[],reference=[],native=[],native_null_empty=[],cleanup=[],
       working_diff=subprocess.check_output(['git','diff','--','surface/compiler'],cwd=ROOT,text=True),
       limits='Finite frozen histories; distinct control classifications. Captured tools/existing Lean cache; no rebuild, Fault-finalization/native theorem, performance or whole-agent claim.')
def save():(OUT/'report.json').write_text(json.dumps(R,indent=2)+'\n')
def guard():
    require(head()==ARGS.head,'HEAD changed during qualification')
    require({k:identity(v) for k,v in TOOLS.items()}==R['tools_before'],'captured tools changed')
    require(all(identity(ROOT/n)==i for n,i in FROZEN.items()),'frozen helper inputs changed')
    require(all(identity(ROOT/n)==i for n,i in COMPILER.items()),'compiler source changed')
def run(label,argv,cwd=ROOT):
    guard();r=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180)
    record=dict(label=label,argv=list(map(str,argv)),cwd=str(cwd),returncode=r.returncode,stdout=r.stdout,stderr=r.stderr)
    R['commands'].append(record);(OUT/(label+'.stdout')).write_text(r.stdout);(OUT/(label+'.stderr')).write_text(r.stderr);save()
    require(r.returncode==0,label+' exit '+str(r.returncode)+': '+r.stderr[-2500:]);guard();return r.stdout
def native(folder,program,entry,rows,null,width,label):
    symbol='vive_helper_window'
    (folder/'generated.c').write_text(run(label+'-export',[TOOLS['nativeC'],'export',program,entry,symbol]))
    arity=len(rows[0]['inputs'])
    require(all(len(r['inputs'])==arity for r in rows),'one physical arity per entry')
    position=rows[0]['span_position']
    formal=[*['uint64_t']*position,'const uint64_t *','size_t',*['uint64_t']*(arity-position),*['uint64_t *']*width]
    (folder/'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\nbool '+symbol+'('+','.join(formal)+');\n')
    (folder/'observer.c').write_text(observer(symbol,rows,null,width))
    for opt in ['O0','O3']:
        binary=folder/('observe-'+opt)
        run(label+'-'+opt+'-compile',[TOOLS['cc'],'-'+opt,'-std=c11','-Wall','-Wextra','-I',CORE/'runtime','-I',folder,'-include',folder/'expected.h',folder/'generated.c',folder/'observer.c','-o',binary])
        for suffix,cohort in [('ordinary',rows)]+([('null-empty',[null])] if null else []):
            argv=[binary]+(['null-empty'] if suffix=='null-empty' else [])
            got=[json.loads(line) for line in run(label+'-'+opt+'-'+suffix,argv).splitlines()]
            require(len(got)==len(cohort),'native observation count '+label)
            for row,actual in zip(cohort,got):
                want=row['expected'];expected=dict(id=row['id'],ok=want['ok'],words=want['words'],
                    raw_outputs=want['words'] if want['ok'] else [2**64-1-i for i in range(width)],unchanged=True)
                require(actual==expected,'native mismatch '+str((label,opt,row['id'],actual,expected)))
                R['native_null_empty' if suffix=='null-empty' else 'native'].append(dict(label=label,optimization=opt,observed=actual))
        processes=subprocess.check_output(['ps','-eo','pid,args'],text=True)
        require(not any(str(binary) in line for line in processes.splitlines()),'owned binary active')
        s=binary.stat();binary.unlink();R['cleanup'].append(dict(path=str(binary),logical_bytes=s.st_size,allocated_bytes=s.st_blocks*512));save()
def reference(label,program,entry,rows,folder):
    tape=folder/'reference-inputs.json';tape.write_text(json.dumps([dict(id=r['id'],procedure=entry,backing=r['backing'],begin=r['begin'],end=r['end'],inputs=r['inputs'],span_position=r['span_position']) for r in rows])+'\n')
    got=json.loads(run(label+'-reference',[LAKE,'env','lean','--run',OUT/'SpanReference.lean',program,tape],CORE))
    require(got==[dict(id=r['id'],**r['expected']) for r in rows],'Reference mismatch '+str((label,got)))
    R['reference'].extend(dict(label=label,observed=r) for r in got);save()
try:
    guard();(OUT/'compiler').mkdir()
    for name in ['word_forwarding.py','readonly_views.py','modules.py','checking.py']:shutil.copy2(ROOT/'surface/compiler'/name,OUT/'compiler'/name)
    shutil.copy2(__file__,OUT/'executed-producer.py');shutil.copy2(Path(__file__).with_name('observer.py'),OUT/'observer.py')
    shutil.copy2(HERE.parent/'forwarding/SpanReference.lean',OUT/'SpanReference.lean')
    fixture=OUT/'fixture';shutil.copytree(HERE,fixture,ignore=shutil.ignore_patterns('__pycache__'))
    packet=json.loads((fixture/'CASES.json').read_text());apis=json.loads((fixture/'APIS.json').read_text())
    def frozen(path, revision):
        contents=subprocess.check_output(['git','show',revision+':'+path.resolve().relative_to(ROOT).as_posix()],cwd=ROOT)
        require(path.read_bytes()==contents,'exact frozen reused input '+str(path))
    rows=[]
    for descriptor in packet['normal']+packet['controls']:
        reuse=descriptor['reuse'];original_path=HERE/reuse['path']
        frozen(original_path,reuse['revision'])
        original,=[r for r in json.loads(original_path.read_text())[reuse['group']] if r['id']==reuse['id']]
        baseline=descriptor['core_baseline'];core_path=HERE/baseline['cases']
        frozen(core_path,baseline['revision'])
        core,=[r for r in json.loads(core_path.read_text())[baseline['group']] if r['id']==baseline['id']]
        provider=descriptor.get('provider',True)
        contract=apis['entries'][descriptor['entry']] if provider else apis['control_entries']['source_only']
        parameters=contract['functions'][descriptor['entry']]['parameters']
        position,=[i for i,(_,kind) in enumerate(parameters) if kind=='Words']
        inputs=[original['inputs'][index] for index in descriptor['public_input_indices']]
        require(len(parameters)==len(inputs)+1,'projected public input arity')
        require(descriptor['output_width']>=len(core['expected']['words']),'independent output width')
        rows.append(dict(original,id=descriptor['id'],entry=descriptor['entry'],provider=provider,
            inputs=inputs,span_position=position,expected=core['expected'],width=descriptor['output_width']))
    require(len(rows)==13 and len(packet['normal'])==9,'nine normal and four separate controls')
    (OUT/'resolved-rows.json').write_text(json.dumps(rows,indent=2)+'\n')
    R['reuse']=dict(comparisons=13,new_numerical_holdouts=0,new_Core_baseline_runs=0,
                   projections='Only frozen public_input_indices applied; backing/origin/results unchanged')
    sys.path.insert(0,str(ROOT))
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.modules import load
    from surface.compiler.frontend import Emitter
    from surface.compiler.shared import emit_shared
    campaigns={}
    for row in rows:
        campaigns.setdefault((row['provider'],row['entry']),[]).append(row)
    for form in ['alias','explicit']:
        for style in ['inline','shared']:
            for (provider,entry),cohort in campaigns.items():
                label=form+'-'+style+'-'+entry;folder=OUT/label;folder.mkdir()
                if provider:
                    source=fixture/('source.vive' if form=='alias' else 'explicit/source.vive')
                    snapshot=json.loads(run(label+'-snapshot',[TOOLS['declarations'],'--snapshot',fixture/'provider.vive']))
                    (folder/'provider-snapshot.json').write_text(json.dumps(snapshot,indent=2)+'\n')
                    library=CoreLibrary.for_source(fixture/'provider.vive',snapshot['interface'],folder)
                    expected_api=apis['entries'][entry]
                else:
                    source=fixture/('source-only/source.vive' if form=='alias' else 'source-only/explicit/source.vive')
                    library=None;expected_api=apis['control_entries']['source_only']
                checked=load(source,library);api=checked.api(entry);require(api==expected_api,'independent API '+label)
                (folder/'api.json').write_text(json.dumps(api,indent=2)+'\n')
                text,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                program=folder/'program.vive';program.write_text(text);(folder/'map.json').write_text(json.dumps(mapping,indent=2)+'\n')
                run(label+'-admission',[TOOLS['vive'],'check',program]);reference(label,program,'surface_export',cohort,folder)
                native(folder,program,'surface_export',cohort,None,cohort[0]['width'],label)
                print('passed '+label,flush=True)
    require(len(R['reference'])==52 and len(R['native'])==104 and len(R['cleanup'])==80,'complete four-way comparisons')
    guard();R.update(status='passed',head_after=head(),tools_after={k:identity(v) for k,v in TOOLS.items()});save()
    print(json.dumps(dict(status='passed',reference=52,native=104,retired=80,new_numerical_holdouts=0,new_Core_baseline=0)),flush=True)
except Exception as error:
    R.update(status='failed',error=str(error));save();raise
