"""Time complete checked planar conversions against fresh and reused stock contexts."""
import argparse
import csv
from datetime import datetime,timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from planar_check import NATIVE_C, BYTE,CACHE,RGB,YUV,build,load,sample,shape
from geometry_bench import middle

# The player cells include the real, branch-distinguishing frame geometries,
# then larger 601 limited and full-range frames in both directions.
CELLS=[(w,h,0,2,2,rng,0,direction) for w,h,rng in [(16,12,0),(31,18,1),(17,13,2),(320,180,1),
                                                       (640,360,2),(1920,1080,1)] for direction in (0,1)]
CELLS.extend([(640,359,1,1,1,1,1,0),(640,359,1,1,1,1,1,1),(321,181,2,5,9,2,2,0),(321,181,2,5,9,2,2,1)])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=NATIVE_C)
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--profile',choices=['portable','aarch64','x86-ssse3','x86-mmxext'])
    p.add_argument('--tsv',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    a=p.parse_args();cc,stock=a.native_c.resolve(),a.stock_build.resolve()
    raw=[];cases=[]
    orders=list(permutations(range(3)));arms=['stock_reused','stock_fresh','vive']
    with TemporaryDirectory(prefix='vive-planar-bench-') as tmp:
        lib=load(build(cc,stock,Path(tmp)))
        profiles=('portable','aarch64','x86-ssse3','x86-mmxext')
        native=lib.planar_native_arithmetic()
        pol=profiles.index(a.profile) if a.profile else native
        if pol and pol!=native and (pol,native)!=(3,2):p.error(f'this stock build provides the {profiles[native]} arithmetic profile')
        lib.planar_policy(pol)
        start=datetime.now(timezone.utc).isoformat();before=os.getloadavg()
        for w,h,sub,layout,matrix,rng,loc,direction in CELLS:
            settings=(sub,layout,matrix,rng,loc,pol)
            source=sample((w,h),settings,direction)
            planar=shape(w,h,sub,layout)
            size=sum(width*height for width,height in planar[:3]) if direction else planar[3][0]*h
            # The canonical export uses physical signed pitches. FFplay's positive
            # frame pitches are used here; the separate corpus covers all signs.
            trial=lib.planar_open(w,h,sub,layout,rng,matrix,loc,pol,direction,0,source,0,17)
            assert trial
            name=f'{RGB[layout]} -> {YUV[sub]}' if direction else f'{YUV[sub]} -> {RGB[layout]}'
            observed={label:{} for label in arms}
            def collect(arm):
                dst=(BYTE*size)();assert lib.planar_run(trial,arm,dst);return bytes(dst)
            try:
                gold=collect(0)
                assert collect(1)==gold and collect(2)==gold,(name,(w,h),'warmup')
                n=max(1,min(200,240_000//(w*h)))
                for block in range(12):
                    for position,arm in enumerate(orders[block%6]):
                        elapsed=lib.planar_measure(trial,arm,n);assert elapsed>0
                        raw.append([name,w,h,matrix,rng,loc,block,position,arms[arm],n,elapsed])
                        observed[arms[arm]][block]=elapsed/n
                assert all(collect(arm)==gold for arm in range(3)),(name,(w,h),'after')
            finally:lib.planar_close(trial)
            measured={'direction':name,'geometry':[w,h],'matrix':matrix,'range':rng,'location':loc,
                      'median_ns_per_frame':{k:statistics.median(v.values()) for k,v in observed.items()}}
            for arm in arms[:2]:
                measured['vive_over_'+arm]=middle([v/observed[arm][i] for i,v in observed['vive'].items()])
            cases.append(measured)
            print(name,w,h,round(measured['vive_over_stock_reused']['median'],3),'× reused',flush=True)
    with a.tsv.open('w') as out:
        writer=csv.writer(out,delimiter='\t',lineterminator='\n')
        writer.writerow(['direction','width','height','matrix','range','location','block','position','arm','iterations','elapsed_ns'])
        writer.writerows(raw)
    machine=subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip() if sys.platform=='darwin' else platform.machine()
    a.report.write_text(json.dumps({'machine':machine,'compiler_archive':cc.parents[4].name,
        'stock':subprocess.check_output([stock/'ffmpeg','-version'],text=True).splitlines()[0],
        'arithmetic':profiles[pol],'start_utc':start,'finish_utc':datetime.now(timezone.utc).isoformat(),
        'load_average_before':before,'load_average_after':os.getloadavg(),'blocks':12,'raw_rows':len(raw),
        'order':'all six permutations twice per cell','clock':'CLOCK_MONOTONIC',
        'boundary':'preallocated real AVFrames. Reused stock times sws_scale_frame. Fresh stock allocates/configures/scales/frees. Vive calls its public checked export including all allocations and filter setup. Identical active pixels verified before and after timing; no allocation hooks or sanitizers.',
        'cases':cases},indent=2)+'\n')


if __name__=='__main__':main()
