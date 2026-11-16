#!/usr/bin/env python3
"""Reproduce or qualify the frozen ignored-payload budget through real Core/native tools."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'surface/tests'))
from surface.tests.fixtures.storage_replay import FIXED_BUDGET, REGRESSED_BUDGET, compiler_snapshot, emitter_command, replay_core
from propagation.transport import caller


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--expect',choices=('regression','fixed'),default='fixed')
    p.add_argument('--lazy-locals',action='store_true',help='check the separate lazy-local experiment with the same source budget')
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();tools=ROOT/'core/.lake/build/bin'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,'HEAD','--','core'],cwd=ROOT,text=True)
    assert not subprocess.check_output(['git','status','--porcelain','--','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    corpus=json.loads((HERE/'cases.json').read_text());template=(HERE/'program.vive.in').read_text()
    assert template.count('@MATCHES@')==1
    compiler_revision = FIXED_BUDGET if args.expect == 'fixed' else REGRESSED_BUDGET
    report=dict(storage_compiler_revision=compiler_revision,status='running',expectation=args.expect,lazy_locals=args.lazy_locals,source_revision=pin,core_tools_built_from=built,
                oracle_freeze='9997d2ba',provider_rejections=corpus['provider_rejections'],commands=[],emissions=[],reference_observations=0,native_observations=0)
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(s):return s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,code=0,emission=False):
        r=subprocess.run(list(map(str,argv)),cwd=ROOT/'core',text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(str(a)) for a in argv],exit_code=r.returncode,stderr=norm(r.stderr))
        row.update(dict(stdout_bytes=len(r.stdout.encode())) if emission else dict(stdout=norm(r.stdout)))
        report['commands'].append(row);save();assert r.returncode==code,(label,r.stdout,r.stderr)
        if code==0:assert not r.stderr,(label,r.stderr)
        return r
    try:
        with compiler_snapshot(HERE.parent / 'emit.py', compiler_revision) as historical:
            for provider_name in corpus['providers']:
                provider=HERE/provider_name
                interface=out / (provider.stem + '.json')
                interface.write_text(run(provider.stem+'-declarations',[tools/'declarations',provider]).stdout)
                for case in corpus['programs']:
                    sites=case['sites'];source=out/(str(sites)+'.surface.vive')
                    source.write_text(template.replace('@MATCHES@','\n'.join([corpus['match']]*sites)))
                    for strategy in ('inline','shared'):
                        for mode in ('normal','temporary'):
                            label=f'{provider.stem}-{sites}-{strategy}-{mode}';directory=out/label;directory.mkdir();target=directory/'emitted.vive'
                            wanted=case['normal_admits'] if mode=='normal' or args.expect=='fixed' else case['regressed_temporary_admits']
                            refusal=corpus['provider_rejections'].get(provider_name)
                            if refusal:wanted=False
                            diagnostic=None
                            if mode=='normal':
                                r=run(label+'-emit',[sys.executable, '-E', historical.parents[2]/'vive', 'emit-core-export',source,'--core-library',provider,
                                    '--core-query','compiled','--lake',lake,'--entry','run','--calls',strategy,'--output',target],code=0 if wanted else 2)
                                if not wanted:diagnostic=json.loads(r.stderr)['diagnostic']
                            else:
                                argv = [source, '--provider', provider, '--interface', interface,
                                        '--output', target, '--entry', 'run', '--calls', strategy]
                                if args.lazy_locals:
                                    argv.append('--lazy-locals')
                                r = run(label+'-emit', emitter_command(historical, argv), code=0 if wanted else 2)
                                if not wanted:
                                    diagnostic = json.loads(r.stderr)['diagnostic']
                            row=dict(provider=provider_name,sites=sites,strategy=strategy,mode=mode,admitted=diagnostic is None)
                            assert row['admitted']==wanted,(label,diagnostic,wanted)
                            if diagnostic is not None:
                                expected=refusal or dict(code='S_LIMIT',message='generated slot budget exceeded')
                                assert {k:diagnostic[k] for k in expected}==expected
                                row['diagnostic']=diagnostic;report['emissions'].append(row);save();continue
                            locals_count=len(next(line for line in target.read_text().splitlines() if line.strip().startswith('locals ')).split())-1
                            row['locals']=locals_count
                            if mode=='normal':assert locals_count==case['normal_locals']
                            elif args.expect=='fixed':assert locals_count<=case['normal_locals'],(label,locals_count)
                            report['emissions'].append(row);save()
                            target = replay_core(target)
                            run(label+'-admit',[tools/'vive','check',target])
                            for probe in corpus['cases']:
                                observed=json.loads(run(label+'-reference-'+str(probe['input']),[tools/'nativeC','reference',target,'surface_export',probe['input']]).stdout)
                                assert observed==probe['reference'],(label,probe,observed);report['reference_observations']+=1
                            c=directory/'generated.c';c.write_text(run(label+'-export',[tools/'nativeC','export',target,'surface_export','vive_outcome'],emission=True).stdout)
                            host=directory/'host.c';host.write_text(caller(1,1))
                            for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}.items():
                                binary=directory/profile
                                run(label+'-'+profile+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',c,host,'-o',binary])
                                actual=[json.loads(line) for line in run(label+'-'+profile+'-run',[binary,*[c['input'] for c in corpus['cases']]]).stdout.splitlines()]
                                assert actual==[c['native'] for c in corpus['cases']],(label,actual);report['native_observations']+=len(actual)
                            save()
        assert len(report['emissions'])==32
        assert report['reference_observations']==(60 if args.expect=='fixed' else 40)
        assert report['native_observations']==(180 if args.expect=='fixed' else 120)
        report['status']='fixed-qualified' if args.expect=='fixed' else 'regression-reproduced'
        save();print(report['status'],report['reference_observations'],'Reference',report['native_observations'],'native')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
