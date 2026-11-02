"""Original four command geometries, complete output controls and child clock.

Source: 0cd9cc70f, ports/ffmpeg/avutil/samplefmt/measure.py.
"""
import os
import resource
import struct
import subprocess
import time

def prepare(root,frames):
    folder=root/str(frames);folder.mkdir(parents=True,exist_ok=True)
    u8=bytes((i*73+i//13+29)&255 for i in range(2*frames))
    signed=bytearray(4*frames);extended=bytearray(20*frames);floating=bytearray(40*frames)
    for i in range(frames):
        struct.pack_into('<hh',signed,4*i,(i*1537+449)%24577-12288,(i*811+1159)%24577-12288)
        for ch in range(10):
            sample=(i*751+ch*997)%24321-12160
            struct.pack_into('<h',extended,20*i+2*ch,sample)
            struct.pack_into('<f',floating,40*i+4*ch,sample/32768)
    (folder/'stereo.u8').write_bytes(u8);(folder/'stereo.s16le').write_bytes(signed)
    (folder/'extended.s16le').write_bytes(extended)
    return {'packed_pad':u8+b'\x80'*(frames*2),'planar_pad':u8+b'\x80'*(frames*2),
            'rate_convert':None,'extended_convert':floating}

def arguments(folder,frames,case):
    if case in ('packed_pad','planar_pad'):
        fmt='u8' if case=='packed_pad' else 'u8p'
        source,container,layout='stereo.u8','u8','stereo'
        graph=f'aformat=sample_fmts={fmt},apad=pad_len={frames}'
        codec,out='pcm_u8','u8'
    elif case=='rate_convert':
        source,container,layout='stereo.s16le','s16le','stereo'
        graph='aresample=32000:osf=s32p,aresample=48000:osf=s16'
        codec,out='pcm_s16le','s16le'
    else:
        source,container,layout='extended.s16le','s16le','5.1.4'
        graph='aresample=48000:osf=fltp'
        codec,out='pcm_f32le','f32le'
    return ['-nostdin','-v','error','-threads','1','-filter_threads','1','-f',container,'-ar','48000',
            '-ch_layout',layout,'-i',str(folder/source),'-af',graph,'-threads','1','-c:a',codec,'-f',out,'-progress','pipe:2','pipe:1']

def progress(stderr):
    fields=dict(s.split('=',1) for s in stderr.decode().splitlines())
    if fields['progress']!='end':raise ValueError(fields)
    return int(fields['total_size']),int(fields['out_time_us'])

def timed(command,cpu,expected,path):
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    start_utc=time.time_ns();start=time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
    child=subprocess.Popen(command,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    observed=os.sched_getaffinity(child.pid)
    _,stderr=child.communicate(timeout=60)
    wall=time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)-start;end_utc=time.time_ns()
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    path.write_bytes(stderr);result=progress(stderr)
    if child.returncode or observed!={cpu} or result!=expected:raise ValueError((command,observed,result,child.returncode))
    return dict(pid=child.pid,observed_affinity=','.join(map(str,sorted(observed))),returncode=child.returncode,
                utc_begin_ns=start_utc,utc_end_ns=end_utc,wall_ns=wall,output_bytes=result[0],output_us=result[1],
                user_us=round((after.ru_utime-before.ru_utime)*1e6),system_us=round((after.ru_stime-before.ru_stime)*1e6),
                voluntary_switches=after.ru_nvcsw-before.ru_nvcsw,involuntary_switches=after.ru_nivcsw-before.ru_nivcsw,
                progress_log=path.name)
