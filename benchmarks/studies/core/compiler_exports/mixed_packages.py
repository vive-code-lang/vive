"""Compare language placement while the callers, contracts, native flags and input tape stay fixed."""
import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.process_memory import RssLauncher

FIXTURE = ROOT/'core/tests/integration/packages/mixed'


def instructions(library, output):
    if sys.platform=='darwin':
        lines=subprocess.check_output(['otool','-s','__TEXT','__text',library],text=True).splitlines()[2:]
        return bytes.fromhex(''.join(word for line in lines for word in line.split()[1:]))
    subprocess.run(['objcopy','-O','binary','--only-section=.text',library,output],check=True)
    return output.read_bytes()


def worker_placement(work, runner, rounds, calls):
    """Compare one and two roots with every body independently placed."""
    project=work/'placement'
    project.mkdir()
    surface={'first':'return less(a,b);','second':'return less(b,a);','less':'return a<b;'}
    core={'first':'call less a b out ?\n  return ok','second':'call less b a out ?\n  return ok',
          'less':'lt a b -> yes no\nyes:\n  set out 1\n  return ok\nno:\n  set out 0\n  return ok'}
    for name in surface:
        (project/(name+'-s.vive')).write_text(f'module ordering; implements {name}(a,b) {{ {surface[name]} }}')
        (project/(name+'-c.vive')).write_text(f'implements {name} in a b out?\n  {core[name]}\nend')
    rng=random.Random(317)
    placement, runtime=[], []
    for roots in (('first',),('first','second')):
        (project/'api.vive').write_text('module ordering; pub domain W=0..100; '
            +''.join(f'pub {root}(a:W,b:W)->Bool; ' for root in roots)+'less(a:W,b:W)->Bool;')
        libraries={}
        sections={}
        for arm in ('core','surface','mixed'):
            files={'core':[],'surface':[]}
            for name in (*roots,'less'):
                language=('surface' if name=='less' else 'core') if arm=='mixed' else arm
                files[language].append(name+'-'+language[0]+'.vive')
            (project/'vive.toml').write_text('[package]\nlanguage="1"\nname="comparisons"\nversion="1"\n'
                '[[module]]\nname="ordering"\ninterface="api.vive"\n'
                +''.join(f'{lang}={json.dumps(paths)}\n' for lang,paths in files.items())
                +'[exports]\n'+''.join(f'"ordering.{n}"="vive_{n}"\n' for n in roots))
            area=work/('placement-'+str(len(roots))+'-'+arm)
            library=area.with_suffix('.so')
            subprocess.run([ROOT/'vive','package','build',project,'--cache',work/'placement-cache',
                            '--emit-dir',area,'-o',library],check=True,stdout=subprocess.DEVNULL)
            units=json.loads((area/'units.json').read_text())
            text=instructions(library,work/'placement-text')
            sections[arm]=(units,text)
            libraries[arm]=library
        controls, baseline=sections['core']
        for arm,(units,text) in sections.items():
            placement.append(dict(roots=len(roots),arm=arm,units=units,same_units=units==controls,
                                  text_bytes=len(text),same_instructions=text==baseline))
        for trial in range(rounds):
            batch=[(arm,root) for arm in libraries for root in roots]
            rng.shuffle(batch)
            for arm,root in batch:
                ns=float(subprocess.check_output([runner,libraries[arm],'vive_'+root,'16',str(calls)]))
                runtime.append(dict(roots=len(roots),arm=arm,entry=root,trial=trial,ns_per_call=ns))
    return placement,runtime


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--rounds',type=int,default=9)
    cli.add_argument('--calls',type=int,default=1000000)
    cli.add_argument('--placement',action='store_true',help='compare a private helper with one or two callers')
    args=cli.parse_args()
    timing, runtime, code = [], [], []
    rng=random.Random(71)
    with tempfile.TemporaryDirectory(prefix='vive-mixed-benchmark-') as tmp:
        work=Path(tmp)
        rss=RssLauncher(work,'clang')
        runner=work/'run'
        subprocess.run(['clang','-std=c11','-O3',Path(__file__).with_name('mixed_calls.c'),'-o',runner,
                        *([] if sys.platform=='darwin' else ['-ldl'])],check=True)
        if args.placement:
            placements, placement_runtime=worker_placement(work,runner,args.rounds,args.calls)
        for trial in range(0 if args.placement else args.rounds):
            arms=['surface','core']
            rng.shuffle(arms)
            libraries={}
            for arm in arms:
                area=work/f'{trial}-{arm}'
                src=area/'src'
                shutil.copytree(FIXTURE,src)
                manifest=src/'vive.toml'
                source=manifest.read_text()
                other=source.replace('"reader.vive",','"policy-core.vive", "reader.vive",').replace('["policy.vive"]','[]')
                def select(language):
                    manifest.write_text(source if language=='surface' else other)
                select(arm)
                def build(stage,action='build',directory=src,cache=None,flags=()):
                    out=area/(stage+'.so')
                    cmd=[ROOT/'vive','package',action,directory,'--cache',cache or area/'cache',*flags]
                    if action in ('build','pack'):
                        cmd.extend(['-o',out])
                    start=time.perf_counter_ns()
                    result=json.loads(subprocess.check_output(rss.command(cmd)))
                    wall=(time.perf_counter_ns()-start)/1e6
                    timing.append(dict(trial=trial,arm=arm,stage=stage,wall_ms=wall,
                        peak_bytes=rss.peak_bytes(),checked=result['checked'],reused=result['reused'],
                        objects=result['objects'],optimized=result['optimized'],linked=result['linked']))
                    return out
                build('cold-check','check',cache=area/'check-cache')
                libraries[arm,'source']=build('cold-build')
                build('noop')
                f=src/('policy.vive' if arm=='surface' else 'policy-core.vive')
                old=f.read_text()
                edit=(old.replace('value != 0','value != 1') if arm=='surface' else old.replace('eq value 0','eq value 1'))
                f.write_text(edit)
                build('private-edit')
                f.write_text(old)
                build('restore')
                select('core' if arm=='surface' else 'surface')
                build('body-language-swap')
                select(arm)
                build('restore-language')
                sd=src/'interface.vive'
                api=sd.read_text()
                sd.write_text(api.replace('pub valid(view input:Bytes, index:Word) -> Bool;',
                                          'pub valid(view input:Bytes, index:Word) -> Bool !{spawn};'))
                build('public-edit')
                sd.write_text(api)
                for layout,flags in [('opaque',[]),('visible',['--body','*'])]:
                    artifact=build('pack-'+layout,'pack',flags=flags)
                    archive=area/(layout+'.vpkg')
                    artifact.rename(archive)
                    client=area/('client-'+layout)
                    client.mkdir()
                    (client/'client.vive').write_text('import packet\nproc root in input:bytes val index:word answer?:word ok = answer err =\n  call packet.valid input index answer ?\n  return ok\nend\n')
                    (client/'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n[[module]]\nname="app"\ncore=["client.vive"]\n[dependencies]\npackets={artifact="../'+archive.name+'"}\n[exports]\n"app.root"="vive_packet_accept"\n')
                    libraries[arm,layout]=build('build-'+layout,directory=client)
            for layout in ('source','opaque','visible'):
                a,b=[instructions(libraries[arm,layout],work/'instructions') for arm in ('surface','core')]
                code.append(dict(trial=trial,layout=layout,surface_bytes=len(a),core_bytes=len(b),identical=a==b))
            batch=[(arm,layout,size) for arm,layout in libraries for size in (16,4096)]
            rng.shuffle(batch)
            for arm,layout,size in batch:
                ns=float(subprocess.check_output([runner,libraries[arm,layout],'vive_packet_accept',str(size),str(args.calls)]))
                runtime.append(dict(trial=trial,arm=arm,layout=layout,bytes=size,ns_per_call=ns))
    info=dict(revision=subprocess.check_output(['git','-C',ROOT,'rev-parse','HEAD'],text=True).strip(),
              cpu=(subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
                   if sys.platform=='darwin' else next(l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name'))),
              clang=subprocess.check_output(['clang','--version'],text=True).splitlines()[0],calls=args.calls,
              rounds=args.rounds,builds=timing,runtime=runtime,instructions=code)
    if args.placement:
        info.update(placement=placements,placement_runtime=placement_runtime)
        args.output.write_text(json.dumps(info,indent=2)+'\n')
        for r in placements:
            print(r['roots'],r['arm'],len(r['units']),r['text_bytes'],r['same_instructions'])
        return
    args.output.write_text(json.dumps(info,indent=2)+'\n')
    for stage in ('cold-check','cold-build','noop','private-edit','body-language-swap','public-edit'):
        print(stage,[(arm,round(statistics.median(x['wall_ms'] for x in timing if x['arm']==arm and x['stage']==stage),2)) for arm in arms])
    for layout in ('source','opaque','visible'):
        print(layout,[(arm,size,round(statistics.median(x['ns_per_call'] for x in runtime if (x['arm'],x['layout'],x['bytes'])==(arm,layout,size)),3)) for arm in arms for size in (16,4096)])


if __name__=='__main__':
    main()
