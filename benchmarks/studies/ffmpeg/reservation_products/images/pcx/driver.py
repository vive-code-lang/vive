"""Replay the PCX packet, retained-frame, whole-command and callback-relink studies."""
from pathlib import Path
import subprocess

from benchmarks.studies.ffmpeg.model import Job
from .fixtures import make


ORIGINS = ('git','official')
ENCODERS = ('rgb24','pal8','monob')
DECODERS = {'rgb-compressed': (8,3,1), 'rgb-raw': (8,3,0),
            'packed': (4,1,1), 'planar': (1,4,1)}
COMMANDS = ('encode-file','encode-pipe','decode-file','decode-pipe','vsynth-file')
SHAPES = (*('encoder-'+name for name in ENCODERS), *('decoder-'+name for name in DECODERS), *COMMANDS)


def timer(path):
    fields=path.read_text().split()
    if fields[1:3]!=['0','0']:
        raise ValueError(f'PCX callback failed: {fields}')
    return dict(operation_ns=int(fields[-2]),operation_cpu_ns=int(fields[-1]),
                observation=fields[:-2])


def build(study,args):
    from .build import prepare
    prepare(study,args)


def jobs(study,products,work):
    selected=products.requested_jobs
    jobs=[]
    for origin in ORIGINS:
        for phase,full,initial in [('',False,False),('full-',True,False),
                                   ('initial-',False,True),('initial-full-',True,True)]:
            prefix=origin+'-'+phase
            height,repeats,frames=(360,32,12) if full else (96,8,3)
            fixtures=work/(prefix+'fixtures')
            fixtures.mkdir(exist_ok=True)
            media={}
            def image(kind):
                if kind not in media:
                    bits,planes,compressed=DECODERS[kind]
                    media[kind]=make(fixtures,kind,bits,planes,640,height,compressed)
                return media[kind]
            for shape in SHAPES:
                name=prefix+shape
                if selected and name not in selected:
                    continue
                callback=shape.startswith(('encoder-','decoder-'))
                labels=['stock','fixed-c','tuned','driver']
                if initial:
                    labels.insert(2,'original')
                elif shape=='encoder-rgb24' or shape in COMMANDS:
                    labels.append('matched-prior')
                programs={}
                for arm in labels:
                    key=origin+'-'+arm
                    if callback:
                        path=study.output(products.cache)/origin/arm/'observer'
                        programs[arm]=products.exe(key+'-observer',path.relative_to(products.cache))
                    else:
                        programs[arm]=study.exe(products,key)
                args={};files={};inputs={}
                if callback:
                    for arm,program in programs.items():
                        output=work/f'{name}-{arm}.bin'
                        files[arm]=output
                        if shape.startswith('encoder-'):
                            fmt=shape.removeprefix('encoder-')
                            args[arm]=[program,'encode',fmt,641 if fmt=='pal8' else 640,height,8,0,repeats,output]
                        else:
                            path,_=image(shape.removeprefix('decoder-'))
                            args[arm]=[program,'decode',path,0,0,0,repeats,output]
                    jobs.append(Job(name,args,Path.read_bytes,repeats,'image',inner_timer=timer,output_files=files))
                    continue
                command,transport=shape.split('-')
                flags=['-nostdin','-v','error','-threads','1']
                if command=='encode':
                    _,pixels=image('rgb-compressed')
                    path=fixtures/'media.rgb'
                    if not path.exists():
                        path.write_bytes(pixels.read_bytes()*frames)
                    options=['-f','rawvideo','-pixel_format','rgb24','-video_size',f'640x{height}',
                             '-framerate','25','-i',path if transport=='file' else 'pipe:0',
                             '-threads:v','1','-c:v','pcx','-f','image2pipe','-']
                    units=frames
                elif command=='decode':
                    path,_=image('rgb-compressed')
                    framing=['-frame_size',path.stat().st_size] if transport=='pipe' else []
                    options=['-f','image2pipe',*framing,'-c:v','pcx','-i',path if transport=='file' else 'pipe:0',
                             '-threads:v','1','-c:v','rawvideo','-f','rawvideo','-']
                    units=1
                else:
                    frames_dir=fixtures/'vsynth'
                    frames_dir.mkdir(exist_ok=True)
                    if not (frames_dir/'00.pgm').exists():
                        gen=study.output(products.cache)/origin/'stock/videogen'
                        subprocess.run([gen,str(frames_dir)+'/'],check=True,stdout=subprocess.DEVNULL)
                    units=13 if full else 2
                    flags=['-v','error','-nostdin','-fflags','+bitexact','-threads','1']
                    options=['-f','image2','-c:v','pgmyuv','-i',frames_dir/'%02d.pgm','-filter_threads','1','-vf','scale',
                             '-frames:v',units,'-threads:v','1','-flags','+bitexact','-c:v','pcx','-f','image2pipe','-']
                for arm,program in programs.items():
                    args[arm]=[program,*flags,*options]
                    if transport=='pipe':
                        inputs[arm]=path
                jobs.append(Job(name,args,Path.read_bytes,units,'frame',discard_timed_stdout=True,
                                stdin_files=inputs or None))
    return jobs
