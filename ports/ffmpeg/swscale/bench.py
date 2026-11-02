"""Compare checked conversion and the pinned stock sws_scale_frame on identical AVFrames."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
from datetime import datetime, timezone
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check import NATIVE_C, CACHE, FORMATS, compile_exports, pixels, stock
sys.path.insert(0, str(HERE.parent/'upstream'))
from avclient import client_link

TIMED = [(2,6), (3,6), (4,6), (5,6), (6,0), (6,2), (6,3), (6,4), (6,5)]


def main(a):
    build = a.stock_build.resolve()
    compiler = a.native_c.resolve()
    started = datetime.now(timezone.utc).isoformat()
    load_start = os.getloadavg()
    qs = []
    samples = []
    with TemporaryDirectory(prefix='vive-packed-bench-') as tmp:
        work = Path(tmp)
        def variant(name):
            if name == 'blocks':
                return HERE/'image.vive'
            folder=work/name
            folder.mkdir()
            for file in ('image.vive','matrix.vive','packed.vive'):
                shutil.copyfile(HERE/file,folder/file)
            subprocess.run(['patch','-sf','-p1','-i',HERE/'mapped-loop.patch'],cwd=folder,check=True)
            if name == 'generic':
                subprocess.run(['patch','-sf','-p1','-i',HERE/'generic-loop.patch'],cwd=folder,check=True)
            return folder/'image.vive'

        selected = 'generic' if a.initial_only else 'maps' if a.with_control and not a.rgb_blocks else 'blocks'
        control_name = 'maps' if a.rgb_blocks else 'generic'
        exports = compile_exports(compiler, work, variant(selected))
        if a.with_control:
            original = work/'control.c'
            with original.open('wb') as sink:
                # Use the same host lane selection for both implementations' monochrome padding.
                sink.write(b'#define vive_sws_image vive_sws_generic\n'
                           b'#define vive_sws_image_lanes vive_sws_generic_lanes\n'
                           b'#include "image_dispatch.c"\n')
                sink.flush()
                subprocess.run([compiler,'export',variant(control_name),'sws_image_lanes','vive_sws_generic_lanes'],stdout=sink,check=True)
            exports.append(original)
        exe = work/'compare'
        cmd = client_link(build)
        pos = cmd.index('ffprobe_g')
        cmd[pos:pos+1] = [exe, '-O3', '-std=c11', '-DVIVE_SWS_WITH_FFMPEG=1', '-I', HERE, '-I', compiler.parents[3]/'runtime',
                          '-I', build, '-I', (build/'src').resolve(),
                          *(['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if a.sanitize else []),
                          *(['-DCOMPARE_GENERIC'] if a.with_control else []), HERE/'compare.c', *exports]
        subprocess.run(cmd, cwd=build, check=True)
        ffmpeg=build/'ffmpeg'
        pairs = ([(i,6) for i in range(9)] + [(6,i) for i in range(9) if i!=6]) if a.verify_only or a.all_directions else TIMED
        if a.rgb_blocks: pairs=[(4,6),(6,4)]
        sizes = [(13,11),(33,8)] if a.verify_only else [(257,129),(640,360),(1920,1080)]
        for w,h in sizes:
            for f,t in pairs:
                data = pixels(f,w,h,False)
                (work/'source').write_bytes(data)
                (work/'reference').write_bytes(stock(ffmpeg,data,f,t,w,h))
                repeats = max(1, a.pixels_per_sample // (w*h))
                run = subprocess.run([exe,str(f),str(t),str(w),str(h),work/'source',work/'reference',
                                      str(repeats),str(0 if a.verify_only else a.blocks)],capture_output=True,text=True)
                if run.returncode:
                    raise RuntimeError(f'{FORMATS[f]}→{FORMATS[t]} {w}x{h}: {run.stderr}')
                ratios = []
                times = {'stock':{}, 'vive':{}, 'generic':{}}
                for line in run.stdout.splitlines():
                    block,order,arm,iters,nanos=line.split('\t')
                    samples.append([FORMATS[f],FORMATS[t],w,h,int(block),int(order),arm,int(iters),int(nanos)])
                    times[arm][int(block)] = int(nanos)/(int(iters)*w*h)
                if run.stdout:
                    ratios=[times['vive'][b]/times['stock'][b] for b in times['stock']]
                info={'source':FORMATS[f],'destination':FORMATS[t],'width':w,'height':h}
                if ratios:
                    q1,_,q3=statistics.quantiles(ratios,n=4,method='inclusive')
                    info.update(stock_ns_per_pixel=statistics.median(times['stock'].values()),
                                vive_ns_per_pixel=statistics.median(times['vive'].values()),
                                vive_over_stock_paired_median=statistics.median(ratios),ratio_iqr=[q1,q3])
                if ratios and a.with_control:
                    pair = [times['vive'][b]/times['generic'][b] for b in times['generic']]
                    q1,_,q3=statistics.quantiles(pair,n=4,method='inclusive')
                    info.update(generic_ns_per_pixel=statistics.median(times['generic'].values()),
                                vive_over_generic_paired_median=statistics.median(pair),generic_ratio_iqr=[q1,q3])
                qs.append(info)
                if not a.verify_only:
                    print(f'{FORMATS[f]}→{FORMATS[t]} {w}x{h} {info["vive_over_stock_paired_median"]:.3f}×',flush=True)
    if a.tsv:
        fields=['source','destination','width','height','block','order','implementation','iterations','elapsed_ns']
        a.tsv.write_text('\t'.join(fields)+'\n'+''.join('\t'.join(map(str,row))+'\n' for row in samples))
    record={'stock':subprocess.check_output([build/'ffmpeg','-version'],text=True).splitlines()[0],
            'compiler_archive':compiler.parents[4].name,'machine':platform.machine(),'system':platform.platform(),
            'processor':subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip() if sys.platform=='darwin' else platform.processor(),
            'sanitized_client':a.sanitize,'clock':'CLOCK_MONOTONIC', 'work':'warm single-thread full-frame call on preallocated aligned AVFrames; allocation, I/O, oracle, compilation excluded',
            'host_context':'shared workstation; other lanes may run correctness builds',
            'start_utc':started,'finish_utc':datetime.now(timezone.utc).isoformat(),'logical_cpus':os.cpu_count(),
            'load_average_1_5_15_before':load_start,'load_average_1_5_15_after':os.getloadavg(),
            'order':('all six permutations repeated across complete blocks' if a.with_control else 'even blocks stock then Vive, odd blocks Vive then stock for each direction/size'),
            'source_arms':{'stock':'libswscale', 'vive':selected, **({'generic':control_name} if a.with_control else {})},
            'blocks':0 if a.verify_only else a.blocks,'target_pixels_per_sample':a.pixels_per_sample,'raw_rows':len(samples),'cases':qs}
    if a.report:a.report.write_text(json.dumps(record,indent=2)+'\n')
    print(f'{len(qs)} direct libswscale and checked outputs matched CLI before timing; {len(samples)} timed samples.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=NATIVE_C)
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--verify-only',action='store_true')
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--all-directions',action='store_true',help='measure all seventeen supported directions')
    history=p.add_mutually_exclusive_group()
    history.add_argument('--initial-only',action='store_true',help='replay the initial generic source against stock')
    history.add_argument('--with-control',action='store_true',help='compare the ordinary fixed-width maps to the original generic loop')
    history.add_argument('--rgb-blocks',action='store_true',help='compare RGB four-pixel blocks to fixed-width maps; implies --with-control')
    p.add_argument('--blocks',type=int,default=12)
    p.add_argument('--pixels-per-sample',type=int,default=1000000)
    p.add_argument('--tsv',type=Path)
    p.add_argument('--report',type=Path)
    args=p.parse_args()
    if args.rgb_blocks: args.with_control=True
    main(args)
