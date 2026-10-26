"""Time stock and checked scanlines inside the registered single-thread PNG decoder."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import statistics
import struct
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from png_build import OUT
from qoi_timing import capture, pixels, table
from qoi_upstream_check import link_line
sys.path.insert(0, str(HERE.parent))
from png_check import SIGNATURE, chunk, scanlines
from reference import RELEASE, REVISION

SIZES = ((128, 96, 160), (512, 384, 12))
CONTENTS = ('noisy-reference', 'repeating-rgba')
BLOCKS = 12
SEED = 8911


def harness(build, work, name):
    link = link_line(build)
    obj, exe = work / (name + '.o'), work / name
    capture([link[0], '-O3', '-std=c11', '-I', (build/'src').resolve(), '-I', build,
             '-c', HERE/'png_timing.c', '-o', obj])
    link = [arg for arg in link if not (arg.startswith('fftools/') and arg.endswith('.o'))]
    pos = link.index('ffmpeg_g')
    link[pos:pos+1] = [str(exe), str(obj)]
    capture(link, cwd=build)
    return exe


def corpus(stock, work):
    cases = {}
    for content in CONTENTS:
        for w, h, reps in SIZES:
            raw = work / f'{content}-{w}.rgba'
            rgba = pixels(w, h, content, stock/'src/tests/reference.pnm')
            raw.write_bytes(rgba)
            rows = [[rgba[i:i+4] for i in range(y*w*4, (y+1)*w*4, 4)] for y in range(h)]
            for interlace, layout in enumerate(('rows', 'adam7')):
                data, kinds = scanlines(rows, 6, 8, interlace, 0)
                hdr = struct.pack('>IIBBBBB', w, h, 8, 6, 0, 0, interlace)
                packet = work / f'{content}-{w}-{layout}.png'
                packet.write_bytes(SIGNATURE + chunk(b'IHDR', hdr) + chunk(b'IDAT', zlib.compress(data)) +
                                   chunk(b'IEND', b''))
                cases[content,w,h,layout] = (raw,packet,reps,kinds)
    return cases


def summarize(rows):
    summary = []
    for content,w,h,layout in sorted({(r['content'],r['width'],r['height'],r['layout']) for r in rows}):
        cell = [r for r in rows if (r['content'],r['width'],r['height'],r['layout']) == (content,w,h,layout)]
        obs = [{r['implementation']:r['elapsed_ns']/r['frames'] for r in cell if r['block'] == b}
               for b in range(1,BLOCKS+1)]
        ratios = sorted(sample['vive']/sample['stock'] for sample in obs)
        summary.append(dict(content=content,width=w,height=h,layout=layout,
                            stock_median_ms=round(statistics.median(v['stock'] for v in obs)/1e6,4),
                            vive_median_ms=round(statistics.median(v['vive'] for v in obs)/1e6,4),
                            paired_vive_over_stock=round(statistics.median(ratios),4),
                            ratio_orderstat_3=round(ratios[2],4),ratio_orderstat_10=round(ratios[9],4)))
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,default=OUT/'stock')
    p.add_argument('--vive-build',type=Path,default=OUT/'vive')
    p.add_argument('--work',type=Path,required=True,help='Directory for generated input and linked harnesses')
    p.add_argument('--out',type=Path,help='Output directory for all timed samples')
    p.add_argument('--condition',default='System background load was uncontrolled.')
    p.add_argument('--source-revision',help='Git revision containing the measured PNG source')
    p.add_argument('--preflight',action='store_true',help='Build, decode and compare every case without a timing campaign')
    args = p.parse_args()
    if not args.preflight and not args.out:
        p.error('--out is required for timing')
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    builds = {'stock':args.stock_build.resolve(), 'vive':args.vive_build.resolve()}
    exes = {name:harness(build,work,name) for name,build in builds.items()}
    cases = corpus(builds['stock'],work)
    for (_,w,h,_),(raw,packet,_,_) in cases.items():
        for exe in exes.values():
            capture([exe,w,h,raw,packet,1])
    print(f'{len(cases)} registered corpus preflights matched every output pixel on both builds.',flush=True)
    if args.preflight:
        return
    args.out.mkdir(parents=True,exist_ok=True)
    order = list(cases)
    rng = random.Random(SEED)
    schedules = {}
    for case in order:
        schedules[case] = ['stock','vive'] * (BLOCKS//2)
        rng.shuffle(schedules[case])
    samples = []
    initial_load = os.getloadavg()
    for block in range(BLOCKS):
        rng.shuffle(order)
        for case in order:
            content,w,h,layout = case
            raw,packet,reps,_ = cases[case]
            first = schedules[case][block]
            for pos,impl in enumerate((first, 'vive' if first=='stock' else 'stock'),1):
                elapsed = int(capture([exes[impl],w,h,raw,packet,reps]))
                samples.append(dict(block=block+1,position=pos,content=content,width=w,height=h,
                                    layout=layout,implementation=impl,frames=reps,
                                    packet_bytes=packet.stat().st_size,elapsed_ns=elapsed))
        table(args.out/'timings.tsv',samples)
        print(f'block {block+1}/{BLOCKS}',flush=True)
    table(args.out/'summary.tsv',summarize(samples))
    system = platform.system()
    if system == 'Darwin':
        cpu = capture(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
    else:
        cpu = next((x.split(':',1)[1].strip() for x in Path('/proc/cpuinfo').read_text().splitlines()
                    if x.startswith('model name')), platform.machine())
    config = dict(s.split('=',1) for s in (builds['stock']/'ffbuild/config.mak').read_text().splitlines()
                  if '=' in s)
    data = dict(ffmpeg_release=RELEASE,ffmpeg_revision=REVISION,png_source_revision=args.source_revision,
                condition=args.condition,load_average_start=initial_load,load_average_end=os.getloadavg(),cpu=cpu,system=system,machine=platform.machine(),
                os=platform.mac_ver()[0] if system=='Darwin' else platform.release(),
                affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else 'unrestricted',
                compiler=capture([config['CC'],'--version'],text=True).splitlines()[0],stock_cflags=config['CFLAGS'],
                vive_cflags='-std=c11 -O3 -fPIC',blocks=BLOCKS,seed=SEED,codec_threads=1,warmups=3,
                clock='CLOCK_MONOTONIC',input='RGBA8; filter types rotate 0 to 4 within each pass; same compressed packets',
                implementation='AV_CODEC_ID_PNG, registered stock or checked png_handle_row; upstream zlib for both',
                timed='send packet, receive frame, release frame; excludes setup, file/packet preparation and pixel comparison',
                cases=[dict(content=k[0],width=k[1],height=k[2],layout=k[3],frames=v[2],lines=len(v[3]),
                            filter_histogram=[v[3].count(i) for i in range(5)],packet_bytes=v[1].stat().st_size)
                       for k,v in cases.items()])
    (args.out/'metadata.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__ == '__main__':
    main()
