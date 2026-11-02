from pathlib import Path
import sys

from model import Job
from reservation_products.filters import common, registered
from reservation_products.filters.build import FATE, command, retrieve
from reservation_products.filters.marked_jobs import counters


def build(study,args):
    registered.build(study,args)
    for origin in common.ORIGINS:
        folder=study.output(args.cache)/origin
        if folder.is_dir(): command([args.cc,'-std=c11','-O3',study.directory/'native-counter.c','-o',folder/'retired'])


def jobs(study,products,work):
    rows=[]
    for origin in common.ORIGINS:
        for mode,fmt in (('di','s16'),('tdi','s32')):
            for block in (0,11):
                for ftz in (0,1):
                    label=f'{mode}-{fmt}-b{block}-ftz{ftz}'
                    kinds=('guest','counts','native') if ftz==0 else ('counts','native','pmu','guest-environment')
                    for kind in kinds:
                        name=f'{origin}-{label}-{kind}'
                        if not common.requested(products,name):continue
                        sample=products.inputs.get('luckynight-wav') or retrieve(FATE,products.cache/'filter-sdk/luckynight.wav')
                        graph=f'asetnsamples=n=23:p=0,lowpass=f=1937:w=0.707:p=2:r={fmt}:transform={mode}:mix=0.625:b={block}:c=FL'
                        args=['-nostdin','-v','error','-threads','1','-filter_threads','1','-bitexact','-t','0.35','-i',sample,
                              '-af',graph,'-c:a','pcm_f64le','-bitexact','-f','f64le','pipe:1']
                        count={};proof={}
                        for role in ('stock','prior','gated'):
                            plain=study.exe(products,origin+'-'+role);tap=plain if role=='stock' else study.exe(products,origin+'-'+role+'-tapped')
                            tail=[label,role,work/(name+'-'+role+'.native.json'),plain,tap,study.exe(products,origin+'-pmu'),*args]
                            proof[role]=[sys.executable,study.directory/'observe.py','proof',*tail]
                            if kind=='guest':
                                symbols='vive_biquad_pcm_integer,vive_biquad_pcm_machine,vbi_pcm_admitted'
                                count[role]=['env','VBI_FTZ=0',sys.executable,study.directory.parent/'marked.py','whole='+symbols,plain,*args]
                            else:count[role]=[sys.executable,study.directory/'observe.py',kind,*tail]
                        rows.append(Job(name,count,Path.read_bytes,15435,'stereo output sample frames',qualification=proof,inner_timer=counters))
    return rows
