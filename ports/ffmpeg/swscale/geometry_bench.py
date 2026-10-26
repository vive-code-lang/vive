"""Compare raw geometry calls to both a reused and a fresh FFmpeg filter context."""
import argparse
import csv
import json
import os
import random
from pathlib import Path
import statistics
import subprocess
import sys
from datetime import datetime, timezone
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check import CACHE, FORMATS, row_bytes
from geometry_check import FILTERS, admitted, resize_stock
from geometry_native import build_caller

SIZES=[(63,47,93,67),(320,180,640,360),(640,360,320,180),(1920,1080,640,360)]


def middle(values):
    q1,_,q3=statistics.quantiles(values,n=4,method='inclusive')
    return {'median':statistics.median(values),'iqr':[q1,q3]}


def checkout_control(work, revision):
    directory=work/'control'
    directory.mkdir()
    files=subprocess.check_output(['git','ls-tree','--name-only',revision+':ports/ffmpeg/swscale'],text=True)
    for file in files.splitlines():
        if file.endswith('.vive'):
            (directory/file).write_bytes(subprocess.check_output(['git','show',revision+':ports/ffmpeg/swscale/'+file]))
    return directory


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--compare',help='also compile this Git revision as a paired whole-call control')
    p.add_argument('--report',type=Path,required=True)
    p.add_argument('--tsv',type=Path,required=True)
    a=p.parse_args()
    cc,build=a.native_c.resolve(),a.stock_build.resolve()
    rows,cases=[],[]
    start=datetime.now(timezone.utc).isoformat()
    before=os.getloadavg()
    with TemporaryDirectory(prefix='vive-geometry-time-') as tmp:
        work=Path(tmp)
        revision=subprocess.check_output(['git','rev-parse',a.compare+'^{commit}'],text=True).strip() if a.compare else None
        control=checkout_control(work,revision) if revision else None
        exe=build_caller(cc,build,work,False,control)
        sizes=[*SIZES,(320,180,320,180)] if control else SIZES
        for dims in sizes:
            sw,sh,dw,dh=dims
            for fmt in ((2,6,4,5) if control else (2,6)):
                data=random.Random(3+sw*7919+sh*17+fmt).randbytes(row_bytes(fmt,sw)*sh)
                (work/'source').write_bytes(data)
                for mode,name in enumerate(FILTERS):
                    if mode and (fmt in (4,5) or (sw,sh)==(dw,dh)):continue
                    if not admitted(fmt,mode,dims):continue
                    (work/'oracle').write_bytes(resize_stock(build/'ffmpeg',data,fmt,dims,name))
                    iterations=max(1,250000//max(sw*sh,dw*dh))
                    proc=subprocess.run([exe,str(fmt),str(mode),*map(str,dims),work/'source',work/'oracle',
                                         str(iterations),'12'],capture_output=True,text=True)
                    if proc.returncode:raise RuntimeError((FORMATS[fmt],name,dims,proc.stderr))
                    labels=['stock_reused','stock_fresh','vive']+(['original'] if control else [])
                    timings={label:{} for label in labels}
                    for line in proc.stdout.splitlines():
                        block,order,arm,iters,ns=line.split('\t')
                        timings[arm][int(block)]=int(ns)/int(iters)
                        rows.append([FORMATS[fmt],name,*dims,int(block),int(order),arm,int(iters),int(ns)])
                    record={'fmt':FORMATS[fmt],'filter':name,'geometry':dims,
                            'median_ns_per_frame':{arm:statistics.median(m.values()) for arm,m in timings.items()}}
                    for arm in (label for label in labels if label!='vive'):
                        record['vive_over_'+arm]=middle([t/timings[arm][b] for b,t in timings['vive'].items()])
                    assert all(len(values)==12 for values in timings.values())
                    cases.append(record)
                    print(f'{FORMATS[fmt]} {name} {dims}: {record["vive_over_stock_reused"]["median"]:.2f}× reused, '
                          f'{record["vive_over_stock_fresh"]["median"]:.2f}× fresh',flush=True)
    with a.tsv.open('w') as sink:
        writer=csv.writer(sink,delimiter='\t',lineterminator='\n')
        writer.writerow(['format','filter','source_width','source_height','width','height','block','order','arm','iterations','elapsed_ns'])
        writer.writerows(rows)
    a.report.write_text(json.dumps({'compiler_archive':cc.parents[4].name,
        'stock':subprocess.check_output([build/'ffmpeg','-version'],text=True).splitlines()[0],
        'machine':subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip(),
        'start_utc':start,'finish_utc':datetime.now(timezone.utc).isoformat(),'load_average_before':before,
        'load_average_after':os.getloadavg(),'clock':'CLOCK_MONOTONIC','blocks':12,'raw_rows':len(rows),
        'boundary':'same input/output AVFrames. Stock reused times sws_scale_frame; stock fresh includes context allocation, setup, scaling and free; Vive uses its public entry, including all checked temporary planes. No allocation hooks or sanitizers during timing.',
        'original_revision':revision,'order':('four Williams-balanced orders, three repetitions each' if revision else
             'all six permutations, twice per condition'),'cases':cases},indent=2)+'\n')


if __name__=='__main__':
    main()
