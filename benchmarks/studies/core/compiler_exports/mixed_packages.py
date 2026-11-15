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
    subprocess.run(['objcopy','--dump-section',f'.text={output}',library],check=True)
    return output.read_bytes()


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--rounds',type=int,default=9)
    cli.add_argument('--calls',type=int,default=1000000)
    args=cli.parse_args()
    timing, runtime, code = [], [], []
    rng=random.Random(71)
    with tempfile.TemporaryDirectory(prefix='vive-mixed-benchmark-') as tmp:
        work=Path(tmp)
        rss=RssLauncher(work,'clang')
        runner=work/'run'
        subprocess.run(['clang','-std=c11','-O3',Path(__file__).with_name('mixed_calls.c'),'-o',runner,
                        *([] if sys.platform=='darwin' else ['-ldl'])],check=True)
        for trial in range(args.rounds):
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
                    (client/'vive.toml').write_text('[package]\nname="client"\nversion="1"\n[[module]]\nname="app"\ncore=["client.vive"]\n[dependencies]\npackets={artifact="../'+archive.name+'"}\n[exports]\n"app.root"="vive_packet_accept"\n')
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
    args.output.write_text(json.dumps(info,indent=2)+'\n')
    for stage in ('cold-check','cold-build','noop','private-edit','body-language-swap','public-edit'):
        print(stage,[(arm,round(statistics.median(x['wall_ms'] for x in timing if x['arm']==arm and x['stage']==stage),2)) for arm in arms])
    for layout in ('source','opaque','visible'):
        print(layout,[(arm,size,round(statistics.median(x['ns_per_call'] for x in runtime if (x['arm'],x['layout'],x['bytes'])==(arm,layout,size)),3)) for arm in arms for size in (16,4096)])


if __name__=='__main__':
    main()
