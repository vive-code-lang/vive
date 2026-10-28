"""Time two source expansions of the published pixel converter on the same compiler."""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from check import CACHE, FORMATS, compile_exports, pixels, stock
sys.path.insert(0, str(HERE.parent / 'upstream'))
from avclient import client_link

RELEASE = 'a52772e66aeabd72a857d3fbbba4bd98c6363a1e'
COMPILER = 'fc5d5d5307b5efda65744ae73528238c06740a34'
NAMES = ('image.vive', 'packed.vive', 'block.vive', 'matrix.vive')
PAIRS = [(i, 6) for i in range(9)] + [(6, i) for i in range(9) if i != 6]


def transform(match):
    name, src, dst, mapper = match.group(1).split()
    read, write = (int(re.search(r'\d+', t).group()) // 8 for t in (src, dst))
    return f"""proc {name} in src:bytes dst:mutbytes out?:word ok = out err =
  locals length:word count:word residue:word read:word written:word sample:word capacity:word
  bytes.len length src
  divmod count residue length {read} ?
  eq residue 0 ?
  bytes.len capacity dst
  divmod capacity residue capacity {write} ?
  le count capacity ?
  set read 0
  set written 0
loop:
  lt read length else done
  bytes.read sample src read {src} ?
  add read read {read}
  call {mapper} sample ?
  bytes.write dst written {dst} sample ?
  add written written {write}
  jump loop
done: set out written
  return ok
end"""


def source(work):
    original, packed = work / 'original', work / 'packed'
    original.mkdir()
    packed.mkdir()
    for name in NAMES:
        data = subprocess.check_output(['git', 'show', f'{RELEASE}:ports/ffmpeg/swscale/{name}'], cwd=HERE)
        (original / name).write_bytes(data)
        text = data.decode()
        if name == 'packed.vive':
            text, count = re.subn(r'^map (.+)$', transform, text, flags=re.M)
            assert count == 11
        (packed / name).write_text(text)
    return original / NAMES[0], packed / NAMES[0]


def summarize(values):
    q1, _, q3 = statistics.quantiles(values, n=4, method='inclusive')
    return {'median': statistics.median(values), 'iqr': [q1, q3]}


def run(a):
    compiler, build = a.native_c.resolve(), a.stock_build.resolve()
    started, loads = datetime.now(timezone.utc).isoformat(), os.getloadavg()
    records, cases = [], []
    with TemporaryDirectory(prefix='vive-packed-ir-') as tmp:
        work = Path(tmp)
        original, packed = source(work)
        exports = compile_exports(compiler, work, packed, image_entry='sws_image')
        control = work / 'control.c'
        with control.open('wb') as out:
            subprocess.run([compiler,'export',original,'sws_image','vive_sws_generic'],stdout=out,check=True)
        command = client_link(build)
        pos = command.index('ffprobe_g')
        exe = work / 'compare'
        command[pos:pos+1] = [exe, '-O3', '-std=c11', '-DCOMPARE_GENERIC',
            '-I', HERE, '-I', compiler.parents[3]/'runtime', '-I', build, '-I', (build/'src').resolve(),
            HERE/'compare.c', *exports, control]
        subprocess.run(command, cwd=build, check=True)
        for w,h in [(257,129), (640,360), (1920,1080)]:
            for f,t in PAIRS:
                data = pixels(f,w,h,False)
                (work/'source').write_bytes(data)
                (work/'oracle').write_bytes(stock(build/'ffmpeg',data,f,t,w,h))
                iters = max(1,1000000 // (w*h))
                out = subprocess.check_output([exe,str(f),str(t),str(w),str(h),work/'source',work/'oracle',str(iters),'12'],text=True)
                by_arm = {x:{} for x in ('stock','packed','published')}
                for line in out.splitlines():
                    block,order,code,repeats,ns=line.split('\t')
                    arm={'stock':'stock','vive':'packed','generic':'published'}[code]
                    by_arm[arm][int(block)]=int(ns)/int(repeats)
                    records.append([FORMATS[f],FORMATS[t],w,h,block,order,arm,repeats,ns])
                case={'source':FORMATS[f],'destination':FORMATS[t],'width':w,'height':h}
                for other in ('published','stock'):
                    case['packed_over_'+other]=summarize([x/by_arm[other][b] for b,x in by_arm['packed'].items()])
                cases.append(case)
                print(f'{FORMATS[f]}→{FORMATS[t]} {w}×{h}: {case["packed_over_published"]["median"]:.3f}× published',flush=True)
    with a.tsv.open('w') as out:
        writer = csv.writer(out,delimiter='\t',lineterminator='\n')
        writer.writerow(['source','destination','width','height','block','order','implementation','iterations','elapsed_ns'])
        writer.writerows(records)
    a.report.write_text(json.dumps({'release_source':RELEASE,'compiler':COMPILER,'stock':'FFmpeg 8.1.1',
        'machine':subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip(),
        'start_utc':started,'finish_utc':datetime.now(timezone.utc).isoformat(),
        'load_1_5_15_before':loads,'load_1_5_15_after':os.getloadavg(),
        'timing':'candidate and published source plus direct stock on the same output-checked AVFrames, all six arm orders twice in 12 blocks',
        'samples':len(records),'cases':cases},indent=2)+'\n')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--tsv',type=Path,required=True)
    p.add_argument('--report',type=Path,required=True)
    run(p.parse_args())
