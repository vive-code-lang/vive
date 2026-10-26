"""Compare original and two checked grayscale filters pairwise against both stock contexts."""
import argparse
import csv
from datetime import datetime,timezone
import json
import os
from pathlib import Path
import random
from shutil import copytree
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

# Replay from the repository root or point to an isolated checkout.
HERE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(HERE))
from check import CACHE,FORMATS,row_bytes
from geometry_bench import checkout_control,middle,SIZES
from geometry_check import FILTERS,resize_stock
import geometry_native


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--original',default='ba46fd75d97413d493062d2fd1f278a140b738b3')
    p.add_argument('--selected-source',type=Path,default=HERE/'gray_resize.vive')
    p.add_argument('--initial',action='store_true',help='include upscaling in the packed-coefficient candidate')
    p.add_argument('--report',type=Path,required=True)
    p.add_argument('--tsv',type=Path,required=True)
    a=p.parse_args()
    cc,stock=a.native_c.resolve(),a.stock_build.resolve()
    raw=[]; conditions=[]
    utc=lambda:datetime.now(timezone.utc).isoformat()
    start=utc();load_before=os.getloadavg()
    with TemporaryDirectory(prefix='vive-gray-comparison-') as t:
        work=Path(t)
        original=checkout_control(work,a.original)
        def variant(name,patch=None):
            directory=work/name
            copytree(original,directory)
            (directory/'gray_resize.vive').write_bytes(a.selected_source.read_bytes())
            if patch:
                subprocess.run(['patch','-s','-p0','-i',Path(__file__).resolve().with_name(patch)],cwd=directory,check=True)
            return directory
        variants={'original':original,'packed_coefficients':variant('packed','all-scales.patch' if a.initial else None),
                  'wide_coefficients':variant('wide','full-width.patch')}
        pairs=[('packed_coefficients','original'),('wide_coefficients','original'),('wide_coefficients','packed_coefficients')]
        exes=[]
        for x,y in pairs:
            d=work/(x+'-'+y);d.mkdir()
            # The two checked arms are compiled in different translation units.
            exes.append(geometry_native.build_caller(cc,stock,d,False,control=variants[y],candidate=variants[x]))
        cells=[(2,mode,dims) for dims in SIZES for mode in (1,2)]
        cells.extend([(2,2,(320,180,320,180)),(2,0,SIZES[-1]),(6,2,SIZES[-1])])
        for k,(fmt,mode,dims) in enumerate(cells):
            sw,sh,dw,dh=dims
            data=random.Random(3+sw*7919+sh*17+fmt).randbytes(row_bytes(fmt,sw)*sh)
            (work/'src').write_bytes(data);(work/'oracle').write_bytes(resize_stock(stock/'ffmpeg',data,fmt,dims,FILTERS[mode]))
            iterations=max(1,250000//max(sw*sh,dw*dh))
            for j in range(3):
                index=(j+k)%3;x,y=pairs[index]
                proc=subprocess.run([exes[index],str(fmt),str(mode),*map(str,dims),work/'src',work/'oracle',str(iterations),'12'],
                                    check=True,capture_output=True,text=True)
                timings={label:{} for label in (x,y,'stock_reused','stock_fresh')}
                for line in proc.stdout.splitlines():
                    block,position,arm,n,ns=line.split('\t');block,position,n,ns=map(int,(block,position,n,ns))
                    arm={'vive':x,'original':y}.get(arm,arm)
                    timings[arm][block]=ns/n
                    raw.append([FORMATS[fmt],FILTERS[mode],*dims,x,y,j,block,position,arm,n,ns])
                case={'fmt':FORMATS[fmt],'filter':FILTERS[mode],'geometry':dims,'candidate':x,'control':y,
                      'median_ns':{arm:statistics.median(times.values()) for arm,times in timings.items()}}
                assert all(len(v)==12 for v in timings.values())
                for arm in (y,'stock_reused','stock_fresh'):
                    case['over_'+arm]=middle([v/timings[arm][b] for b,v in timings[x].items()])
                conditions.append(case)
    with a.tsv.open('w') as out:
        writer=csv.writer(out,delimiter='\t',lineterminator='\n')
        writer.writerow(['format','filter','sw','sh','dw','dh','candidate','control','pair_position','block','position','arm','iterations','elapsed_ns'])
        writer.writerows(raw)
    a.report.write_text(json.dumps({'original':a.original,'compiler_archive':cc.parents[4].name,
        'stock':subprocess.check_output([stock/'ffmpeg','-version'],text=True).splitlines()[0],
        'machine':subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip(),
        'start_utc':start,'finish_utc':utc(),'load_before':load_before,'load_after':os.getloadavg(),
        'raw_rows':len(raw),'blocks':12,'four_arm_order':'all four Williams-balanced rows, three repetitions each',
        'boundary':'Identical aligned AVFrames and active pixels per pair. Each arm is a complete call; stock reused runs sws_scale_frame, stock fresh creates/configures/scales/frees the context. Both checked arms include all temporary allocation and filter preparation. Compare ratios within the same pair and block.',
        'cases':conditions},indent=2)+'\n')
    print(len(conditions),'paired cells;',len(raw),'timed arm-blocks with identical stock oracle pixels.')
if __name__=='__main__':main()
