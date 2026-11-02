"""Registered MPEG-1 Layer I/II parser and complete file decoder on the three original streams."""
from pathlib import Path

from benchmarks.studies.ffmpeg.model import Job


SOURCES={'iso-layer1':(1,256),'fate-layer2':(2,256),'encoder-layer2':(2,64)}


def build(study,args):
    from .build import prepare
    prepare(study,args)


def jobs(study,products,work):
    jobs=[]
    for origin in ('git','official'):
        for key,(layer,original_copies) in SOURCES.items():
            for full in (False,True):
                for codec in (f'mp{layer}',f'mp{layer}float'):
                    fmt='f32le' if codec.endswith('float') else 's16le'
                    for kind in ('avcodec','ffmpeg'):
                        name=f'{origin}-'+('full-' if full else '')+f'{key}-{codec}-{kind}'
                        if products.requested_jobs and name not in products.requested_jobs:
                            continue
                        copies=original_copies if full else study.manifest['quick_copies'][key][kind]
                        media=work/f'{origin}-{key}-{copies}.mp{layer}'
                        if not media.exists():
                            fixture=products.inputs.get(key,study.output(products.cache)/origin/'inputs'/key)
                            media.write_bytes(fixture.read_bytes()*copies)
                        commands={};qualification={};outputs={}
                        for arm in ('stock','checked'):
                            ref=f'{origin}-{arm}'
                            if kind=='avcodec':
                                path=study.output(products.cache)/origin/arm/'avcodec-client'
                                exe=products.exe(ref+'-client',path.relative_to(products.cache))
                                base=[exe,codec,media,4096]
                                outputs[arm]=work/f'{name}-{arm}.pcm'
                                qualification[arm]=[*base,outputs[arm]]
                                commands[arm]=[*base,'-']
                            else:
                                base=[study.exe(products,ref),'-v','error','-nostdin','-threads','1',
                                      '-c:a',codec,'-i',media,'-map','0:a:0','-c:a','pcm_'+fmt,'-f']
                                qualification[arm]=[*base,fmt,'-']
                                commands[arm]=[*base,'null','-']
                        jobs.append(Job(name,commands,Path.read_bytes,copies,'original stream',
                                        qualification=qualification,output_files=outputs or None,
                                        discard_timed_stdout=True))
    return jobs
