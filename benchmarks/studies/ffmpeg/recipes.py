"""Bounded workloads built from the original FFmpeg command and corpus generators."""
from functools import partial
import json
from pathlib import Path
import struct
import subprocess
import zlib

from model import HERE, ROOT, PORT, Job

STOCK = 'full-media-builtin-release/stock/ffmpeg'
CHECKED = 'full-media-builtin-release/vive/ffmpeg'
APP = 'full-media-builtin-release/standalone/vive-ffmpeg'
FIXTURES = HERE/'fixtures'


def raw(path):
    data = path.read_bytes()
    if not data:
        raise ValueError(f'{path.name} produced an empty media payload')
    return data


def sized(expected, path):
    data = raw(path)
    if len(data) != expected:
        raise ValueError(f'{path.name} produced {len(data)} bytes, expected {expected}')
    return data


def media(stock,path,frames=None,parse_stream=False):
    probe = stock.with_name('ffprobe')
    packet_flags=[] if parse_stream else ['-fflags','+nofillin+noparse']
    args = [probe,'-v','error',*packet_flags,'-show_streams','-show_packets','-show_data',
        '-show_entries','stream=index,codec_name,codec_type,profile,width,height,pix_fmt,sample_rate,channels,extradata,time_base:packet=stream_index,pts,dts,duration,flags,size,data','-of','json',path]
    description = json.loads(subprocess.check_output(args))
    if not description['packets']:
        raise ValueError(f'{path.name} has no packets')
    if frames is not None:
        video = {s['index'] for s in description['streams'] if s['codec_type']=='video'}
        observed = sum(p['stream_index'] in video for p in description['packets'])
        if observed != frames:
            raise ValueError(f'{path.name} has {observed} video packets, expected {frames}')
    decoded = []
    for stream in description['streams']:
        typ = stream['codec_type']
        if typ not in ('audio','video'): continue
        opts = ['-c:a','pcm_s16le','-f','s16le'] if typ=='audio' else ['-c:v','rawvideo','-f','rawvideo']
        decoded.append(subprocess.check_output([stock,'-v','error','-threads','1','-i',path,
                    '-map',f"0:{stream['index']}",*opts,'pipe:1']))
    return description,decoded


def g711(products,work):
    from bench import CASES
    from fixtures import bench_input,command
    profiles={'standalone':'vive','substituted':'substituted','table-standalone':'vive','table-substituted':'substituted'}
    executables={}
    for profile,actor in profiles.items():
        archive=json.loads((PORT/'results'/('mac-process-'+profile)/'environment.json').read_text())
        name=archive['commands']['encode-mulaw'][actor][0].split('.research-cache/ffmpeg/',1)[1]
        executables[profile]=(products.exe(profile,name),'ffmpeg' if actor=='substituted' else 'vive')
    stock=products.exe('stock','build/ffmpeg')
    executables={'stock':(stock,'ffmpeg'),**executables}
    jobs=[]
    for name,infmt,payloadfmt,outfmt in CASES:
        data=bench_input(payloadfmt,8000)
        source=work/(name+'.input')
        if infmt=='wav':
            bare=work/(name+'.raw')
            bare.write_bytes(data)
            codec='pcm_s16le' if payloadfmt=='s16le' else 'pcm_alaw'
            subprocess.run([stock,'-v','error','-y','-f',payloadfmt,'-ar','8000','-ac','1','-i',bare,
                            '-c:a',codec,'-f','wav',source],check=True)
        else:
            source.write_bytes(data)
        arms={label:command(exe,dialect,infmt,source,outfmt,'-') for label,(exe,dialect) in executables.items()}
        jobs.append(Job(name,arms,partial(sized,8000*(2 if outfmt=='s16le' else 1)),8000,'sample'))
    return jobs,'Complete 8,000-frame raw and WAVE G.711 commands including startup, decode/encode, output and exit. The original standalone and registered candidates use their own argument dialects, with direct and table-based implementations observed against stock.'


def encode(products,work):
    from results.encode.bench import CASES, command, make_input
    stock = products.exe('stock','vive-media-img2dec-close-builtin/stock/ffmpeg')
    release='releases/fc09155c15ee972453a04eae1f4735a66183d631/c-control-repaired/public'
    checked = products.exe('checked',release+'/vive/vive-ffmpeg')
    source=work/'short.y4m'
    make_input(source,CASES['short'])
    arms={'stock':command(stock,'stock',source),'checked':command(checked,'vive',source)}
    control=products.exe('control',release+'/c/vive-ffmpeg')
    arms['control']=command(control,'c',source)
    return [Job('mpeg4-b-pictures',arms,partial(media,stock,frames=CASES['short'][2]),CASES['short'][2],'frame')], 'The original 48×32, nine-frame Y4M encode with two B pictures, GOP 12 and quantizer 3. Compare extradata, complete packets, timestamps and decoded frames before timing the full process.'


def recode(products,work,variant):
    from results.recode.bench import CASES, command
    stock = products.exe('stock','vive-media-img2dec-close-builtin/stock/ffmpeg')
    defaults = {'serial':'releases/a096baad8cf1b459545ac04a481d6772cadd0fe6/serial-c-control/public/vive/vive-ffmpeg',
        'parallel':'parallel-promoted/public/vive-ffmpeg','hflip':'releases/9e5bd7eff6890479ecba83b62c3e1c100e28e1a7/public/vive-ffmpeg',
        'audio':'releases/b9d23b1eea1487a30895d9713829ff247cdb302d/public/vive-ffmpeg'}
    checked = products.exe('checked',defaults[variant])
    source=FIXTURES/'recode-short.mkv'
    if variant=='audio':
        from results.recode.av.bench import make_input
        from recode.av.check import command as audio_command
        fixtures=work/'source';fixtures.mkdir(); (fixtures/'short.mkv').write_bytes(source.read_bytes())
        source,_,_=make_input(stock,fixtures,work,'short',None)
        commands={arm:audio_command(exe,source,'-') for arm,exe in [('stock',stock),('checked',checked)]}
    elif variant=='hflip':
        from results.recode.hflip.bench import filtered_command
        commands={arm:filtered_command(exe,source) for arm,exe in [('stock',stock),('checked',checked)]}
    else:
        commands={arm:command(exe,source) for arm,exe in [('stock',stock),('checked',checked)]}
        if variant=='serial':
            control=products.exe('control','releases/a096baad8cf1b459545ac04a481d6772cadd0fe6/serial-c-control/public/c/vive-ffmpeg')
            commands['control']=command(control,source)
        if variant=='parallel':
            serial=products.exe('serial','parallel-promoted/serial/vive-ffmpeg')
            commands['serial']=command(serial,source)
    return [Job('recode-'+variant,commands,partial(media,stock,frames=CASES['short'][2]),CASES['short'][2],'frame')], 'Complete short MPEG-4 Matroska recode using the original input and arguments. Compare packet timing, codec extradata and every decoded video/audio byte. Parallel includes the original serial control.'


def registered_decode(products,work,kind):
    table = {
        'h264':('h264-idct/stock/ffmpeg','h264-idct/vive/ffmpeg',ROOT/'ports/ffmpeg/results/h264-idct/streams/high.h264','h264','yuv420p'),
        'h264-lossless':('release-media-next/stock/ffmpeg','h264-pred-lossless/vive/ffmpeg',
                         ROOT/'ports/ffmpeg/h264_pred_streams/lossless-422-x264-164.h264','h264','yuv422p'),
        'qoi':('vive-qoi-substitution/stock/ffmpeg','vive-qoi-substitution/vive/ffmpeg',
               ROOT/'benchmarks/cases/ports/ffmpeg/video/video_common/qoi-noisy.qoi','image2pipe','rgba'),
    }
    s,c,source,demux,pixel=table[kind]
    stock=products.exe('stock',s); checked=products.exe('checked',c)
    frames=1 if kind=='qoi' else 8
    args=['-v','error','-threads','1','-f',demux,*(['-c:v','qoi'] if kind=='qoi' else []),'-i',source,'-map','0:v:0','-frames:v',str(frames),
          '-pix_fmt',pixel,'-threads:v','1','-f','rawvideo','pipe:1']
    if kind=='qoi':
        width,height=struct.unpack('>II',source.read_bytes()[4:12])
        expected=width*height*4
    elif kind=='h264-lossless':
        expected=96*80*2*frames
    else:
        expected=320*192*3//2*frames
    return [Job(kind,{'stock':[stock,*args],'checked':[checked,*args]},partial(sized,int(expected)),frames,'frame')], 'Decode a retained original elementary stream through both registered decoders and compare complete raw output. This process-inclusive clock includes demux, output and exit.'


RECIPES = {'g711':g711,'mpeg4-encode':encode,
    **{name:partial(recode,variant=name) for name in ('serial','parallel','hflip','audio')},
    **{name:partial(registered_decode,kind=name) for name in ('h264','h264-lossless','qoi')}}

from registered import bsf, filters, lossless, play, png, qoi_resident, v360_mpeg4
RECIPES["v360-mpeg4"] = v360_mpeg4
RECIPES.update({'png':png,'qoi-resident':qoi_resident,'play':play,
    **{name:partial(filters,variant=name) for name in ('transpose','volume','resample')},
    **{name:partial(lossless,codec=name) for name in ('ffv1','flac')},
    **{name:partial(bsf,mode=name) for name in ('chomp','dump-extra')}})

from registered import packet_audio
RECIPES.update({name:partial(packet_audio,variant=name) for name in ('mp3','pcm24','ima')})

from registered import transcode,webp
RECIPES.update({'transcode':transcode,'webp':webp})

from archived import ARCHIVED
RECIPES.update(ARCHIVED)

from packet_products import RECIPES as PACKET_PRODUCTS
RECIPES.update(PACKET_PRODUCTS)

from registered import aiff,probe
RECIPES.update({'aiff':aiff,'ffprobe':probe})

from registered import probe_scalar
RECIPES['ffprobe-scalar']=probe_scalar

from amr_decode import RECIPES as AMR_PRODUCTS
RECIPES.update(AMR_PRODUCTS)

from pcm_roundtrip import RECIPES as PCM_ROUNDTRIPS
RECIPES.update(PCM_ROUNDTRIPS)

from mp3_synthesis.receiver import synthesis as fixed_mp3_synthesis
RECIPES['mp3-synthesis'] = fixed_mp3_synthesis
from mp3_synthesis.receiver import window as mp3_float_window
RECIPES['mp3-window'] = mp3_float_window

from reservation_products import recipes as reservation_recipes
RECIPES.update(reservation_recipes())
