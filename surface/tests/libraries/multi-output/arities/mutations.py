#!/usr/bin/env python3
"""Re-admit wrong Core translations and detect them with frozen source answers."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from surface.tests.cross_layer.word_arities import MODES
from importlib import import_module
factory=import_module('surface.tests.libraries.multi-output.arities.sources')


def mutate(text,kind,family):
    rows=text.splitlines()
    call,= [r for r in rows if r.strip().startswith('call deliver ')]
    good,bad=call.split(' -> ',1)[1].split()
    def block(label):
        start=rows.index(label+':')+1
        end=next(i for i in range(start,len(rows)) if rows[i].strip().startswith(('jump ','return ')))
        return start,end
    good_start,good_end=block(good);bad_start,bad_end=block(bad)
    header=next(r for r in rows if r.startswith('proc surface_export '))
    outputs=re.findall(r'\b(\w+)\?:word',header.split(' ok ',1)[0])
    assert outputs
    if kind=='refusal-tag':
        assert family['ok_fields']==family['err_fields']==0 and len(outputs)==1
        index,=[i for i in range(bad_start,bad_end) if rows[i]=='  set '+outputs[0]+' '+str(family['order'].index('Err'))]
        rows[index]='  set '+outputs[0]+' '+str(family['order'].index('Ok'))
    elif kind=='refusal-fields':
        snapshots=[i for i in range(bad_start,bad_end) if re.fullmatch(r'  set v\d+ v\d+',rows[i])]
        assert len(snapshots)==3
        a,b=snapshots[1:];left,right=rows[a].split(),rows[b].split()
        rows[a]='  set '+left[1]+' '+right[2];rows[b]='  set '+right[1]+' '+left[2]
    elif kind in ('error-upper-guard','success-upper-guard'):
        start,end,upper=(bad_start,bad_end,59) if kind=='error-upper-guard' else (good_start,good_end,19)
        index,=[i for i in range(start,end) if re.fullmatch(r'  le v\d+ '+str(upper)+r' else \w+',rows[i])]
        rows.pop(index)
    else:
        assert kind=='success-padding' and family['ok_fields']==0 and len(outputs)==4
        index,=[i for i in range(good_start,good_end) if rows[i]=='  set '+outputs[1]+' 0']
        rows[index]='  set '+outputs[1]+' 7'
    changed='\n'.join(rows)+'\n';assert changed!=text
    return changed


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();core=ROOT/'core'
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    pin=git('rev-parse','HEAD');built=git('rev-parse',args.core_tools_built_from)
    guarded=['core','surface/compiler','surface/tools',str(HERE.parent.relative_to(ROOT))]
    assert not git('status','--porcelain','--',*guarded) and not git('diff',built,pin,'--','core')
    corpus=json.loads((HERE/'cases.json').read_text());manifest=json.loads((HERE/'mutants.json').read_text())
    families={f['id']:f for f in corpus['families']}
    data=dict(status='running',route='admitted-word-arity-mutations-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,normal_admission=False,oracle_freeze='fc514362',
        mutation_freeze='08788874',commands=[],programs=[],runs=[],reference_observations=0,native_observations=0,
        scope='Deliberately wrong Core programs, not valid Surface outputs or updated source maps. Every changed program must pass actual Core and differ from the unchanged source oracle; no normal admission or proof claim.')
    def norm(value):return str(value).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        result=subprocess.run(list(map(str,argv)),cwd=cwd,capture_output=True,text=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(a) for a in argv],cwd=norm(cwd),exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row);save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    save()
    try:
        run('compiler-version',['clang-18','--version'])
        run('lean-version',[lake,'env','lean','--version'],cwd=core)
        for mutation in manifest['mutants']:
            family=families[mutation['family']];directory=out/mutation['id'];directory.mkdir()
            provider=directory/'provider.vive';provider.write_text(factory.provider(family))
            source=directory/'source.vive';source.write_text(factory.source(family))
            interface=directory/'interface.json';interface.write_text(run(mutation['id']+'-declarations',[core/'.lake/build/bin/declarations',provider]))
            original=next(c for c in family['cases'] if c['id']==mutation['case'])
            intended=dict(inputs=original['inputs'],ok=not original.get('trap',False),words=original.get('words',[]),fault=None)
            assert intended==mutation['intended'] and intended!=mutation['mutated']
            for storage in ('ordinary','temporary','lazy'):
                for calls in ('inline','shared'):
                    name='-'.join((mutation['id'],storage,calls));place=directory/(storage+'-'+calls);place.mkdir()
                    program=place/'program.vive'
                    receipt=json.loads(run(name+'-emit',[sys.executable,HERE.parent/'emit.py',source,'--provider',provider,
                        '--interface',interface,'--entry',mutation['entry'],'--calls',calls,'--storage',storage,'--output',program]))
                    assert receipt['public_admission'] is False and receipt['source']==source.read_text()
                    ordinary=program.read_text();changed=mutate(ordinary,mutation['kind'],family);program.write_text(changed)
                    data['programs'].append(dict(subject=name,mutation=mutation['id'],family=family['id'],entry=mutation['entry'],
                        storage=storage,calls=calls,source=source.read_text(),api=receipt['api'],outputs=receipt['outputs'],
                        ordinary_core=ordinary,mutated_core=changed,ordinary_mappings=receipt['mappings']))
                    run(name+'-check',[core/'.lake/build/bin/vive','check',program])
                    observed=json.loads(run(name+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                        program,'surface_export',','.join(map(str,original['inputs']))],cwd=core))
                    assert observed==mutation['mutated'] and observed!=intended,(name,observed,mutation)
                    data['runs'].append(dict(receiver='reference',subject=name,case=original,intended=intended,observed=observed,detected=True))
                    data['reference_observations']+=1
                    c=place/'generated.c';c.write_text(run(name+'-export',[core/'.lake/build/bin/nativeC','export',program,'surface_export','vive_arity'],emission=True))
                    for mode,flags in MODES.items():
                        binary=place/mode
                        run(name+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(receipt['outputs']),
                            '-I',core/'runtime',c,HERE/'observer.c','-o',binary])
                        actual=json.loads(run(name+'-'+mode,[binary,*original['inputs']]))
                        assert actual==observed and actual!=intended
                        data['runs'].append(dict(receiver='native',subject=name,mode=mode,case=original,intended=intended,observed=actual,detected=True))
                        data['native_observations']+=1
                    save()
        assert data['reference_observations']==36 and data['native_observations']==108 and len(data['programs'])==36
        assert git('rev-parse','HEAD')==pin and not git('status','--porcelain','--',*guarded)
        data['status']='passed';save();print('PASS:36 Reference/108 native admitted wrong translations detected')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
