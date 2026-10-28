"""Unchanged literal value oracle through consuming Core scalar snapshots."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
TESTS = ROOT/'surface/tests'
sys.path.insert(0,str(TESTS))
from parameters.replay import wanted
from propagation.transport import caller


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake',required=True)
    parser.add_argument('--cc',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc);assert cc
    env = dict(os.environ,PATH=str(lake.parent)+os.pathsep+os.environ['PATH'])
    report = dict(status='running',freeze='a1f42e43',source=subprocess.check_output(
        ['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),core_tools=args.core_tools_built_from,
        groups={},controls=[],commands=[])
    def save():
        path=out/'result.json';temporary=path.with_suffix('.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(path)
    def run(label,argv,code=0):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,capture_output=True,text=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=result.returncode,
            stderr_bytes=len(result.stderr.encode()),stderr=result.stderr))
        assert result.returncode==code,(label,result.returncode,result.stderr[-2500:])
        return result
    def observations(result):return [json.loads(line) for line in result.stdout.splitlines()]
    def reference(label,path,cases,entry='surface_export'):
        run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path])
        return observations(run(label,[lake,'env','lean','--run',TESTS/'results/Reference.lean',
            path,entry,*[','.join(map(str,c['inputs'])) for c in cases]]))
    def native(label,path,arity,width,cases,flags,sanitized=False,entry='surface_export'):
        c,host,binary=[out/(label+suffix) for suffix in ('.c','-host.c','.bin')]
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,entry,'vive_outcome']).stdout)
        host.write_text(caller(arity,width))
        run(label+'-compile',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,host,'-o',binary])
        result=run(label,[binary,*[','.join(map(str,c['inputs'])) for c in cases]])
        if sanitized:assert not result.stderr
        return observations(result)
    corpus=json.loads((HERE.parent/'writeback/cases.json').read_text())
    # Fail on a fixture-selection typo before compiling the execution matrix.
    assert all(any(c['entry']=='exits' and c['inputs']==value for c in corpus['cases'])
               for value in ([1,0],[1,1],[3,2]))
    profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fno-pie','-no-pie',
        '-fsanitize=address,undefined','-fno-sanitize-recover=all']}
    save()
    try:
        run('core-source',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        report['compiler']=run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        value=json.loads((HERE/'val-cases.json').read_text())
        expected=list(map(wanted,value['cases']))
        report['explicit_val_control']=dict(reference=reference('val-reference',ROOT/value['source'],value['cases'],value['entry']),native={})
        assert report['explicit_val_control']['reference']==expected
        for profile,flags in profiles.items():
            actual=native('val-'+profile,ROOT/value['source'],1,1,value['cases'],flags,profile=='sanitized',value['entry'])
            assert actual==expected
            report['explicit_val_control']['native'][profile]=actual
        for mode in ('ok','err','both'):
            provider=HERE/(mode+'.vive')
            for strategy in ('inline','shared'):
                for entry,(arity,width) in corpus['dimensions'].items():
                    label=mode+'-'+strategy+'-'+entry
                    cases=[c for c in corpus['cases'] if c['entry']==entry]
                    expected=list(map(wanted,cases))
                    program=out/(label+'.vive')
                    run(label+'-surface',[ROOT/'surface/vive','emit-core-export',HERE.parent/'writeback/program.vive',
                        '--core-library',provider,'--lake',lake,'--core-query','compiled','--entry',entry,
                        '--calls',strategy,'--output',program])
                    actual=reference(label+'-reference',program,cases)
                    assert actual==expected,(label,actual,expected)
                    group=report['groups'][label]=dict(reference=actual,native={})
                    for profile,flags in profiles.items():
                        actual=native(label+'-'+profile,program,arity,width,cases,flags,profile=='sanitized')
                        assert actual==expected,(label,profile,actual,expected)
                        group['native'][profile]=actual
                    save()
        for strategy in ('inline','shared'):
            text=(out/('both-'+strategy+'-exits.vive')).read_text()
            call=re.search(r'call rewrite (\w+) (\w+) (\w+) ->',text);assert call
            copied=call[1]
            original=re.findall(r'^\s*set '+copied+r' (\w+)\s*$',text[:call.start()],re.M)[-1]
            # Move the whole argument plan, including its vacant-slot repair,
            # onto the original. Replacing only the call correctly fails Core
            # admission when later code reads the now-consumed original.
            bypass=text.replace(call[0],f'call rewrite {original} {call[2]} {call[3]} ->',1)
            before,after=bypass.split('  call rewrite ',1)
            assert after.count(f'  set {copied} 0\n')==2
            bypass=before+'  call rewrite '+after.replace(f'  set {copied} 0\n',f'  set {original} 0\n')
            mutations=[('bypass-copy',bypass,
                        ([1,0],[1,1]),[[0,0,3],[1,0,3]]),
                       ('missing-payload-guards',re.sub(r'(?m)^\s*le \w+ 31 else \w+\n','',text),
                        ([3,2],),[[1,3,32]])]
            for kind,changed,values,wrong_words in mutations:
                assert changed!=text
                label=strategy+'-'+kind;program=out/(label+'.vive');program.write_text(changed)
                cases=[next(c for c in corpus['cases'] if c['entry']=='exits' and c['inputs']==value) for value in values]
                ref=reference(label+'-reference',program,cases)
                observed=native(label,program,2,3,cases,['-O2'])
                wrong=[dict(inputs=value,ok=True,words=words,fault=None) for value,words in zip(values,wrong_words)]
                assert ref==observed==wrong and all(actual!=wanted(case) for actual,case in zip(observed,cases))
                report['controls'].append(dict(id=label,admitted=True,reference=ref,native=observed,detected=True))
            text=(out/('both-'+strategy+'-repeated.vive')).read_text()
            call=re.search(r'call pair (\w+) (\w+) (\w+) ->',text);assert call and call[1]!=call[2]
            program=out/(strategy+'-alias.vive')
            program.write_text(text.replace(call[0],f'call pair {call[1]} {call[1]} {call[3]} ->',1))
            refused=run(strategy+'-alias',[CORE/'.lake/build/bin/vive','check',program],1)
            assert 'requires a verified read-only scalar parameter' in refused.stderr
            report['controls'].append(dict(id=strategy+'-alias',rejected=True,diagnostic=refused.stderr))
        report.update(status='passed',reference_count=sum(len(g['reference']) for g in report['groups'].values()),
            native_count=sum(len(v) for g in report['groups'].values() for v in g['native'].values()))
    except BaseException as error:
        report.update(status='failed',error=repr(error));raise
    finally:save()
    print(f"PASS: {report['reference_count']} Reference/{report['native_count']} native; 4 admitted mutations, 2 alias refusals")


if __name__=='__main__':main()
