"""Measure registered metadata pulls with the original option and dictionary shapes."""
from pathlib import Path
import subprocess

from model import Job
from reservation_products.filters.build import FATE, retrieve
from reservation_products.filters.common import ORIGINS, graph_clock, requested
from reservation_products.filters.registered import build

SHAPES = [('audio-exact','ametadata','select:key=key:value=r46','r46',1),
          ('audio-modify','ametadata','modify:key=key:value=updated','current',12),
          ('audio-prefix-long','ametadata','select:key=key:value=r46:function=starts_with','r46'+'abcd'*1024,1),
          ('video-suffix-long','metadata','select:key=key:value=tail:function=ends_with','V'*800+'tail',1),
          ('video-numeric','metadata','select:key=key:value=1:function=greater','2',12),
          ('video-delete','metadata','delete:key=key','temporary',3),
          ('audio-direct-print','ametadata','print:key=key:file=/dev/null:direct=1','printed',1),
          ('audio-buffered-print','ametadata','print:key=key:file=/dev/null','printed',1)]


def payload(study,products,work,origin,audio):
    key = 's16le' if audio else 'gray'
    if key in products.inputs:
        return products.inputs[key]
    target = work/(origin+'-'+key)
    if target.is_file():
        return target
    cli = study.exe(products,origin+'-stock-cli')
    if audio:
        source = products.inputs.get('luckynight-wav') or retrieve(FATE,products.cache/'filter-sdk/luckynight.wav')
        args = ['-ss','1','-i',source,'-t','0.05','-map','0:a:0','-ar','48000','-ac','2','-f','s16le']
    else:
        # The archived R45 video input may be supplied in full or as its original 3,072-byte gray frame.
        if 'picture' in products.inputs:
            args = ['-i',products.inputs['picture'],'-frames:v','1','-map','0:v:0','-vf','scale=64:48,format=gray']
        else:
            args = ['-f','lavfi','-i','testsrc=size=64x48:rate=1','-frames:v','1','-vf','format=gray']
        args += ['-threads','1','-f','rawvideo']
    subprocess.run([cli,'-nostdin','-v','error','-threads','1','-filter_threads','1',*args,'-y',target],check=True)
    return target


def jobs(study,products,work):
    result = []
    shapes = [(case,filt,options,value,keys,('stock','native','selected')) for case,filt,options,value,keys in SHAPES]
    prefix = [('prefix-3-of-4099','starts_with','r46','r46'+'abcd'*1024),
              ('prefix-3-of-65539','starts_with','r46','r46'+'abcd'*16384),
              ('prefix-3-of-3','starts_with','r46','r46'), ('prefix-384','starts_with','a'*384,'a'*384+'z'),
              ('prefix-4096','starts_with','a'*4096,'a'*4096+'z'), ('equals-800','same_str','A'*800,'A'*800),
              ('suffix-800','ends_with','Z'*800,'AB'+'Z'*800)]
    shapes += [(case,'ametadata','select:key=key:value='+pattern+':function='+method,value,1,
                ('native','selected','bounded','wide')) for case,method,pattern,value in prefix]
    for origin in ORIGINS:
        for case,filt,options,value,keys,roles in shapes:
            name = origin+'-'+case
            if requested(products,name):
                raw = payload(study,products,work,origin,filt=='ametadata')
                args = [filt,'mode='+options,value,keys]
                cmd = {r:[study.exe(products,origin+'-'+r),*args,256,raw] for r in roles}
                proof = {r:[study.exe(products,origin+'-'+r+'-proof'),*args,1,raw] for r in cmd}
                result.append(Job(name,cmd,Path.read_bytes,6*256,'registered frame pulls',
                                  qualification=proof,inner_timer=graph_clock,operation_units=256))
    return result
