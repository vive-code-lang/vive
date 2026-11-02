"""Registered FFmpeg AVCodec and complete-program clocks on original image inputs."""
from functools import partial
from pathlib import Path
import json
import random
import subprocess
import sys
import tarfile

from model import Job

HERE = Path(__file__).resolve().parent


def registered_clock(path):
    elapsed, output_bytes, guard, calls = map(int,path.read_text().split())
    return dict(operation_ns=elapsed, output_bytes=output_bytes, guard=guard, registered_calls=calls)


def command_clock(path):
    return json.loads(path.read_text())


def complete_output(expected, path):
    value = path.read_bytes()
    if expected is not None and value != expected:
        raise ValueError(f'{path.name} disagrees with the independent input pixels or packet')
    if not value:
        raise ValueError(f'{path.name} returned no media')
    return value


def synthetic(codec, work, ffmpeg):
    cases = []
    rng = random.Random(923)
    if codec == 'sgi':
        width,height = 259,129
        patterns = [(pattern,fmt,unit) for pattern in ('flat','noise') for fmt,unit in [('gray',1),('rgba64le',8)]]
    else:
        width,height = 320,180
        patterns = [(pattern,fmt,unit) for fmt,unit in [('gray',1),('bgr24',3)] for pattern in ('flat','noise')]
    for pattern,fmt,unit in patterns:
        name = pattern+'-'+fmt if codec=='sgi' else ('bgr' if fmt=='bgr24' else 'gray')+'-'+pattern
        if codec == 'sgi':
            data = bytes(range(unit))*(width*height) if pattern == 'flat' else rng.randbytes(width*height*unit)
        else:
            data = bytes((y*9+j*31+(x*29 if pattern=='noise' else x//55))&255
                         for y in range(height) for x in range(width) for j in range(unit))
        raw = work/(name+'.raw')
        raw.write_bytes(data)
        args = ['-v','error','-f','rawvideo','-pixel_format',fmt,'-video_size',f'{width}x{height}',
                '-i',raw,'-frames:v','1','-threads','1','-c:v',codec,'-rle','1','-f','image2pipe','pipe:1']
        packet = work/(name+'.'+codec)
        packet.write_bytes(subprocess.check_output([ffmpeg,*args]))
        cases.append((name,fmt,width,height,raw,packet))
    return cases


def resident(study, executables, name, operation, path, fmt, width, height, calls, expected):
    codec = study.id
    if codec == 'xwd':
        params = [operation,path,fmt,width,height,calls]
    else:
        params = ['enc' if operation=='encode' else 'dec',path,fmt,width,height,1,calls,'resident']
    timed = {arm:[ffmpeg.with_name('bench'),*params] for arm,ffmpeg in executables.items()}
    if operation=='encode':
        argv = ['-v','error','-f','rawvideo','-pixel_format',fmt,'-video_size',f'{width}x{height}','-i',path,
                '-frames:v','1','-threads','1','-c:v',codec,*([] if codec=='xwd' else ['-rle','1']),'-f','image2pipe','pipe:1']
    else:
        pixfmt = ['-pix_fmt',fmt] if fmt!='none' else []
        argv = ['-v','error','-f','image2','-c:v',codec,'-i',path,'-frames:v','1','-threads','1',
                '-c:v','rawvideo',*pixfmt,'-f','rawvideo','pipe:1']
    qual = {arm:[ffmpeg,*argv] for arm,ffmpeg in executables.items()}
    return Job(operation+'-'+name,timed,partial(complete_output,expected),calls,'registered frame',
               inner_timer=registered_clock,qualification=qual)


def whole(study, executables, work, name, channel, operation, files, frames, expected=None):
    common = {arm:[study.id,ffmpeg,channel,operation,work/(name+'-'+arm+'.sgi'),*files]
              for arm,ffmpeg in executables.items()}
    def commands(mode):
        return {arm:[sys.executable,HERE/'command.py',mode,*args] for arm,args in common.items()}
    return Job(name,commands('time'),partial(complete_output,expected),frames,'frame',
               inner_timer=command_clock,qualification=commands('qualify'))


def jobs(study,products,work):
    executables = {arm:study.exe(products,arm) for arm in study.manifest['arms']}
    if study.id=='xwd':
        return xwd_jobs(study,executables,work)
    media = products.inputs.get('media',study.output(products.cache)/'media')
    return image_jobs(study,executables,media,work)


def image_jobs(study,executables,media,work,cases=None):
    codec=study.id
    calls=18 if codec=='sgi' else 24
    if cases is None:
        cases=synthetic(codec,work,next(iter(executables.values())))
    result=[]
    for name,fmt,width,height,raw,packet in cases:
        result.append(resident(study,executables,name,'encode',raw,fmt,width,height,calls,packet.read_bytes()))
        result.append(resident(study,executables,name,'decode',packet,fmt,width,height,calls,raw.read_bytes()))
    if codec=='sgi':
        real=['libav_rgb24.sgi','libav_rgba64_rle.sgi']
        group=sorted(name for name in study.manifest['fixtures'] if name.endswith('_rle.sgi'))
    elif codec=='targa':
        real=['CTC16.TGA','CTC24.TGA','UTC24.TGA']
        group=sorted(name for name in study.manifest['fixtures'] if name.startswith('C') and name.endswith('.TGA'))
    else:
        real=group=sorted(study.manifest['fixtures'])
    for name in real:
        result.append(resident(study,executables,Path(name).stem,'decode',media/name,'none',0,0,calls,None))
    for channel in ('file','pipe'):
        result.append(whole(study,executables,work,channel+'-originals',channel,'transcode',
                            [media/f for f in group],len(group)))
    return result


def xwd_jobs(study,executables,work):
    inputs=xorg_inputs(study.directory,work)
    result=[]
    for name,(fmt,width,height,_) in study.manifest['xorg'].items():
        raw=inputs/(name+'.raw')
        packet=inputs/(name+'.xwd')
        calls=512 if name.endswith('-8') else 256
        result.append(resident(study,executables,name,'encode',raw,fmt,width,height,calls,None))
        result.append(resident(study,executables,name,'decode',packet,fmt,width,height,calls,raw.read_bytes()))
        stacked=work/(name+'-16.xwd');stacked.write_bytes(packet.read_bytes()*16)
        decoded=raw.read_bytes()*16
        for channel in ('file','pipe'):
            for op in ('decode','transcode'):
                expected=len(decoded).to_bytes(8,'big')+decoded if op=='decode' else None
                result.append(whole(study,executables,work,'whole-'+name+'-'+channel+'-'+op,
                                    channel,op,[stacked],16,expected))
    return result


def xorg_inputs(directory,work):
    inputs=work/'xorg'
    with tarfile.open(directory/'fixtures.tar.gz') as fixtures:
        fixtures.extractall(inputs,filter='data')
    return inputs
