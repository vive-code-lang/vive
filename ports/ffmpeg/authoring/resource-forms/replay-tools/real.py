"""Run the release, test hooks and sanitized Matroska packet-copy binaries against stock."""
from pathlib import Path
import importlib.util, json, os, subprocess as sp, sys, tempfile, types

sys.path.insert(0,str(Path(__file__).resolve().parent))
from study import ROOT, W, SAN
sys.path.insert(0,str(ROOT/'ports/ffmpeg/upstream'))
from avclient import client_link

STOCK=Path(os.getenv('VIVE_STUDY_STOCK',ROOT/'.research-cache/ffmpeg/vive-media-twelve-builtin/stock'))
def run():
    base=W/'remux/base'
    results=W/'runtime'; results.mkdir(exist_ok=True)
    prog=results/'entry.c'
    prog.write_text('#include "host.h"\nint main(int argc, char **argv) { return remux_command(argc, argv); }\n')
    spec=importlib.util.spec_from_file_location('frozen_remux_acceptance',base/'check.py')
    oracle=importlib.util.module_from_spec(spec);spec.loader.exec_module(oracle)
    oracle.ANNEX_B=ROOT/'ports/ffmpeg/results/h264-idct/streams/high.h264'
    link=client_link(STOCK); i=link.index('ffprobe_g')
    flags=['-std=c11','-O3','-fPIC','-I',str(base),'-I',str(ROOT/'core/runtime'),'-I',str(STOCK),'-I',str((STOCK/'src').resolve())]
    real={}
    # Check the C as a whole at a common path so __FILE__ in ASan descriptors is consistent.
    # The baseline/bindings objects are bit-identical, but every final binary below is linked and run.
    for variant in ('base','bindings'):
        d=results/variant;d.mkdir(exist_ok=True)
        products={}
        for name,extra in [('release',[]),('hooks',['-DVIVE_REMUX_TESTS']),('sanitized',['-DVIVE_REMUX_TESTS',*SAN])]:
            objects=[W/'remux'/variant/('sanitized.o' if name=='sanitized' else 'normal.o')]
            for path in (prog,base/'command.c',base/'host.c'):
                dest=results/(name+'-'+path.stem+'.o')
                if variant=='base':sp.run([link[0],*flags,*extra,'-c',path,'-o',dest],check=True)
                objects.append(dest)
            exe=d/name
            cmd=link.copy();cmd[i:i+1]=[str(exe),*map(str,objects),*extra]
            sp.run(cmd,cwd=STOCK,check=True)
            products[name]=exe
        for mode in ('hooks','sanitized'):
            with tempfile.TemporaryDirectory(prefix='media-',dir=results) as work:
                report=oracle.campaign(types.SimpleNamespace(stock=STOCK,app=products['release'],diagnostic=products[mode]),Path(work))
            path=d/(mode+'.json')
            path.write_text(json.dumps(report,separators=(',',':'))+'\n')
            real[variant+'/'+mode]={'stock_version':report['stock_version'],'successful_copy_cases':len(report['cases']),
                'refusals_per_arm':{arm:list(items) for arm,items in report['refusals'].items()},
                'coverage':list(report),'raw':str(path.relative_to(W))}
            print(variant,mode,len(report['cases']),{a:len(v) for a,v in report['refusals'].items()},flush=True)
    (results/'summary.json').write_text(json.dumps(real,indent=2)+'\n')
if __name__=='__main__':run()
