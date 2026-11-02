"""Original registered image controls, complete FFmpeg commands and their work units."""
from functools import partial
from pathlib import Path
import json
import os
import subprocess
import sys

from model import Job
from reservation_products import studies
from reservation_products.images.receiver import complete_output, command_clock, image_jobs, registered_clock, resident, synthetic, xorg_inputs

HERE=Path(__file__).resolve().parent


def trial(name,arms,args,operation,path,fmt,width,height,rle,calls,expected=None,fixed=False):
    timed={arm:[exe,*args,('resident' if fixed else arm)]for arm,exe in arms.items()}
    qual={arm:[exe.with_name('qualify-'+(arm if fixed else 'same')),operation,path,fmt,width,height,rle,arm]for arm,exe in arms.items()}
    return Job(name,timed,partial(complete_output,expected),calls,'registered frame',registered_clock,qual)


def whole(name,family,arms,route,op,source,frames,expected=None):
    def commands(mode):
        return {a:[sys.executable,HERE/'variant_command.py',mode,family,a,exe,route,op,source,frames]for a,exe in arms.items()}
    return Job(name,commands('time'),partial(complete_output,expected),frames,'frame',command_clock,commands('qualify'))


def crossed_clock(original_calls,path):
    groups={};addresses=[]
    for row in path.read_text().splitlines():
        kind,*fields=row.split()
        if kind=='address':addresses.append(fields[1]);continue
        group,role,elapsed,witness=map(int,fields)
        if group>=0:groups.setdefault(group,{})[role]=(elapsed,witness)
    if len(set(addresses))!=4 or any(len({w for _,w in rows.values()})!=1 for rows in groups.values()):
        raise ValueError('XWD descriptor address or output guard disagrees')
    return dict(operation_ns=sum(rows[3][0]for rows in groups.values()),original_calls_per_group=original_calls,
                group_times_ns=[[rows[i][0]for i in range(4)]for rows in groups.values()],
                group_guards=[rows[0][1]for rows in groups.values()],addresses=addresses)


def xwd(study,foundation,arms,products,work):
    inputs=xorg_inputs(foundation.directory,work);out=next(iter(arms.values())).parent
    original=json.loads((study.directory/'original-counts.json').read_text())
    actual=json.loads(products.inputs['resident-counts'].read_text()) if 'resident-counts' in products.inputs else {k:48 for k in original}
    installed={'native':foundation.output(products.cache)/'stock/prefix/bin/ffmpeg',
               'signed':foundation.output(products.cache)/'checked/prefix/bin/ffmpeg','tight':out/'normal-selected/ffmpeg'}
    result=[]
    for name,full_count in original.items():
        fmt,w,h,_=study.manifest['xorg'][name];calls=actual[name]
        packet=inputs/(name+'.xwd');raw=inputs/(name+'.raw')
        for op in ('encode','decode'):
            source=packet if op=='decode' else raw
            timed={v:[out/('cross-'+v),op,source,fmt,w,h,calls]for v in ('palette','rectangular','tight')}
            qual={v:[out/'qualify-same',op,source,fmt,w,h,-1,v]for v in timed}
            result.append(Job('registered-'+name+'-'+op,timed,partial(complete_output,raw.read_bytes() if op=='decode' else None),calls*16,
                              'registered frame',partial(crossed_clock,full_count),qual))
        if w<319:continue
        stack=work/(name+'-stream.xwd');stack.write_bytes(packet.read_bytes()*16)
        for i in range(16):os.link(packet,work/(name+'-'+f'{i:02}'+'.xwd'))
        for channel in ('file','pipe','numbered'):
            path=work/(name+'-%02d.xwd') if channel=='numbered' else stack
            for op in ('decode','transcode'):
                expected=raw.read_bytes()*16 if op=='decode' else None
                result.append(whole('whole-'+name+'-'+channel+'-'+op,'xwd',arms,channel,op,path,16,expected))
                result.append(whole('installed-'+name+'-'+channel+'-'+op,'xwd',installed,channel,op,path,16,expected))
    return result


def jobs(study,products,work):
    foundation=studies()[study.manifest['foundation']]
    arms={arm:study.exe(products,arm) for arm in study.manifest['arms']}
    if foundation.id=='xwd':return xwd(study,foundation,arms,products,work)
    media=products.inputs.get('media',foundation.output(products.cache)/'media')
    ffmpeg=foundation.output(products.cache)/'repaired/ffmpeg'
    synthetic_images=synthetic(foundation.id,work,ffmpeg)
    result=[]
    if foundation.id=='sgi':
        packets=[(name,packet,400)for name,_,_,_,_,packet in synthetic_images]
        packets.extend((name,media/(name+'.sgi'),128) for name in ('libav_rgb24','libav_rgba64_rle'))
        for name,packet,calls in packets:
            result.append(trial('decode-'+name,arms,['dec',packet,'none',0,0,1,calls],'decode',packet,'none',0,0,1,calls,fixed=True))
    elif foundation.id=='sunrast':
        frames=[(name,fmt,w,h,raw) for name,fmt,w,h,raw,_ in synthetic_images]
        frames.extend(('gray257-'+p,'gray',257,5,study.directory/'fixtures'/('gray-257x5-'+p+'.raw')) for p in ('flat','noise','escapes','pairs'))
        for name,fmt,w,h,raw in frames:
            result.append(trial('encode-'+name,arms,['enc',raw,fmt,w,h,1,64],'encode',raw,fmt,w,h,1,64))
    else:
        packets={name:packet for name,_,_,_,_,packet in synthetic_images if name in ('gray-flat','gray-noise','bgr-noise')}
        packets.update({name:media/(name+'.TGA') for name in ('UTC24','CTC16','CTC24')})
        for name,packet in packets.items():
            result.append(trial('decode-'+name,arms,['dec',packet,'none',0,0,0,96],'decode',packet,'none',0,0,0,96))
        programs={arm:exe.with_name('ffmpeg-'+arm)for arm,exe in arms.items()}
        for route in ('file','pipe'):
            result.append(whole('whole-UTC24-'+route,'targa',programs,route,'decode',media/'UTC24.TGA',32))
    out=next(iter(arms.values())).parent
    normal={'repaired':foundation.output(products.cache)/'repaired/ffmpeg','selected':out/'normal-selected/ffmpeg'}
    for job in image_jobs(foundation,normal,media,work,synthetic_images):
        job.name='normal-'+job.name
        result.append(job)
    if foundation.id=='sunrast':
        decoders={'stock':out/'pristine/ffmpeg',**normal}
        for name in sorted(foundation.manifest['fixtures']):
            job=resident(foundation,decoders,Path(name).stem,'decode',media/name,'none',0,0,32,None)
            job.name='pristine-'+job.name
            result.append(job)
    return result
