#!/usr/bin/env python3
"""Qualify candidate or normal bundles against the frozen named-export control."""
import argparse
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
MODES=importlib.import_module('surface.tests.export-groups.baseline').MODES
evidence=importlib.import_module('surface.tests.export-groups.bundle_evidence')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--baseline-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--mode',choices=('candidate','normal'),default='candidate')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    old=args.baseline_artifacts.resolve();prior=json.loads((old/'report.json').read_text());evidence.validate(prior)
    previous={r['group']:r for r in prior['groups']}
    core=ROOT/'core';lake=args.lake.absolute();native=core/'.lake/build/bin/nativeC'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='surface-bundle-flow-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,control_source=prior['source_revision'],exact_core=0,freeze='b67fae5c',privacy_freeze='57a20fc7',normal_bundle_admission=args.mode=='normal',
        commands=[],groups=[],runs=[],refusals=[],mutation=None,reference_observations=0,native_observations=0,exact_c=0)
    if args.mode=='normal':data['mode']='normal'
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(old),'$BASELINE').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False,code=0):
        result=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row);save();assert result.returncode==code,(label,result.stdout,result.stderr)
        assert not result.stderr if code==0 else result.stderr
        return result.stdout if code==0 else result.stderr
    save()
    try:
        modules=json.loads((HERE/'modules/cases.json').read_text())
        scenarios=[('plain',HERE/'program.vive',json.loads((HERE/'cases.json').read_text())['cases']),
            ('modules',HERE/'modules/entry.vive',modules['cases']),
            ('privacy',HERE/'bundle-privacy.vive',json.loads((HERE/'bundle-privacy.json').read_text())['cases'])]
        for change in modules['changed_bodies']:
            directory=out/('source-'+change['id']);shutil.copytree(HERE/'modules',directory)
            path=directory/change['file'];text=path.read_text();assert text.count(change['before'])==1
            path.write_text(text.replace(change['before'],change['after']))
            scenarios.append((change['id'],directory/'entry.vive',[{k:change[k] for k in ('entry','input','ok','words')}]))
        for scenario,source,cases in scenarios:
            for calls in ('inline','shared'):
                label=scenario+'-'+calls;directory=out/label;control=previous[label]
                entries=[p['entry'] for p in control['products']]
                argv=([sys.executable,'-c',evidence.EMIT_CODE,source,calls,directory,*entries] if args.mode=='candidate' else
                    [ROOT/'surface/vive','emit-core-exports',source,'--bundle','--calls',calls,'--output-dir',directory,
                        *[v for e in entries for v in ('--entry',e)]])
                reply=json.loads(run(label+'-emit',argv))
                manifest=json.loads((directory/'manifest.json').read_text())
                inspection=json.loads(run(label+'-inspect',[ROOT/'surface/vive','edit','inspect',source,'--entry',entries[0]]))
                assert reply['core_module']==manifest['core_module']=='exports.vive'
                assert reply['revision']==manifest['revision']==inspection['revision']
                assert reply['core_admission']==manifest['core_admission']=='not-run'
                assert reply['entries']==[p['entry'] for p in manifest['entries']]==entries
                assert {p.name for p in directory.iterdir()}=={'manifest.json','exports.vive',*[n for p in manifest['entries'] for n in (p['core'],p['source_map'])]}
                products=[]
                for product,baseline in zip(manifest['entries'],control['products'],strict=True):
                    assert product==dict(entry=baseline['entry'],core=baseline['core'],
                        source_map=Path(baseline['core']).with_suffix('.map.json').name,
                        core_entry=baseline['root'],api=baseline['api'])
                    assert (directory/product['core']).read_bytes()==(old/label/product['core']).read_bytes()
                    assert json.loads((directory/product['source_map']).read_text())==baseline['mappings']
                    data['exact_core']+=1;products.append(baseline)
                module=directory/manifest['core_module']
                assert module.read_bytes()==(old/label/'module.vive').read_bytes()
                run(label+'-admit',[core/'.lake/build/bin/vive','check',module])
                many=directory/'many';pairs=[v for p in products for v in (p['root'],p['symbol'])]
                assert not run(label+'-many',[native,'export-many',module,many,*pairs])
                for product in products:
                    entry=product['entry'];prefix=label+'-'+entry
                    c=many/(product['symbol']+'.c')
                    separate=run(prefix+'-separate',[native,'export',module,product['root'],product['symbol']],emission=True)
                    assert c.read_bytes()==separate.encode()==(old/label/'many'/c.name).read_bytes();data['exact_c']+=1
                    observed=run(prefix+'-reference',[lake,'env','lean','--run',HERE/'BundleReference.lean',module,
                        product['root'],*[r['input'] for r in product['cases']]],cwd=core)
                    assert [json.loads(l) for l in observed.splitlines()]==[{k:r[k] for k in ('ok','words')} for r in product['cases']]
                    data['reference_observations']+=len(product['cases'])
                libraries=[]
                for mode,flags in MODES.items():
                    library=directory/('libbundle-'+mode+'.so')
                    run(label+'-'+mode+'-library',['clang-18','-std=c11',*flags,'-fPIC','-shared','-I',core/'runtime',
                        *[many/(p['symbol']+'.c') for p in products],'-o',library])
                    libraries.append(dict(mode=mode,bytes=library.stat().st_size))
                    for product in products:
                        entry=product['entry'];prefix=label+'-'+entry+'-'+mode;binary=directory/(entry+'-'+mode)
                        run(prefix+'-observer',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(product['outputs']),
                            '-Dvive_export='+product['symbol'],HERE/'observe.c',library,'-Wl,-rpath,'+str(directory),'-o',binary])
                        for row in product['cases']:
                            actual=json.loads(run(prefix+'-'+str(row['input']),[binary,row['input']]))
                            assert actual=={k:row[k] for k in ('ok','words')}
                            data['runs'].append(dict(group=label,entry=entry,mode=mode,input=row['input'],observed=actual));data['native_observations']+=1
                duplicate=directory/'duplicate.vive';shutil.copyfile(directory/products[0]['core'],duplicate)
                bad=directory/'duplicate-root.vive';bad.write_text('import '+products[0]['core']+'\nimport duplicate.vive\n')
                error=run(label+'-duplicate',[core/'.lake/build/bin/vive','check',bad],code=1)
                assert 'bundle_entry_0' in error and any(word in error.lower() for word in ('duplicate','ambiguous','already'))
                data['refusals'].append(dict(group=label,kind='duplicate-public-root',detected=True))
                if scenario=='privacy' and calls=='shared':
                    helper=next(line.split()[2] for line in (directory/products[0]['core']).read_text().splitlines() if line.startswith('private proc '))
                    hidden=directory/'outside-helper.vive'
                    hidden.write_text('import '+products[0]['core']+'\nproc outside in n:word value:word ok = err =\n  call '+helper+' n value ?\n  return ok\nend\n')
                    error=run(label+'-private',[core/'.lake/build/bin/vive','check',hidden],code=1)
                    assert helper in error and any(word in error.lower() for word in ('unknown','private','visible','not found','undefined'))
                    data['refusals'].append(dict(group=label,kind='outside-private-helper',detected=True))
                data['groups'].append(dict(group=label,scenario=scenario,calls=calls,products=products,libraries=libraries,reply=json.loads(norm(json.dumps(reply))),
                    manifest=manifest,core_module_source=module.read_text(),independent_revision=inspection['revision']));save()
        directory=out/'plain-inline';wrong=out/'wrong-root'
        assert not run('wrong-root-admitted',[native,'export-many',directory/'exports.vive',wrong,'bundle_entry_2','vive_square'])
        binary=wrong/'observe'
        run('wrong-root-build',['clang-18','-std=c11','-O2','-DOUTPUTS=1','-Dvive_export=vive_square','-I',core/'runtime',
            wrong/'vive_square.c',HERE/'observe.c','-o',binary])
        actual=json.loads(run('wrong-root-observe',[binary,3]));expected=next(r for r in scenarios[0][2] if r['entry']=='square' and r['input']==3)
        assert actual==dict(ok=True,words=[6]) and actual!={k:expected[k] for k in ('ok','words')}
        data['mutation']=dict(kind='wrong-admitted-entry-binding',observed=actual,expected={k:expected[k] for k in ('ok','words')},detected=True)
        assert len(data['groups'])==10 and data['exact_c']==18 and data['reference_observations']==86 and data['native_observations']==258
        assert len(data['refusals'])==11
        assert data['exact_core']==18
        data['status']='passed';save();evidence.validate_flow(data);print('PASS:10 internal Surface bundles,18 exact original Core/C products,86 Reference/258 native,11 refusals and admitted wrong-entry detection')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
