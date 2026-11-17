"""Qualify the real libswresample path using matched FFmpeg executables."""
import argparse
from fractions import Fraction
import io
import json
import math
import os
import platform
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from kernel_check import kernel
# name, input/output Hz, channels, input width, filter options, expected checked branch
CASES = [
    ('automatic-u8', 32000, 48000, 1, 1, '', 'common'),
    ('automatic-u8-surround', 48000, 32000, 6, 1, '', 'common'),
    ('exact-stereo', 44100, 48000, 2, 2, 'tsf=s16p', 'common'),
    ('fractional-stereo', 48000, 44100, 2, 2, 'tsf=s16p:phase_shift=2:exact_rational=0', 'linear'),
    ('discrete-six-channel', 44100, 32000, 6, 2, 'tsf=s16p:phase_shift=3:linear_interp=0', 'common'),
    ('blackman-down', 88200, 44100, 1, 2, 'tsf=s16p:filter_type=blackman_nuttall', 'common'),
    ('cubic-up', 24000, 48000, 2, 2, 'tsf=s16p:filter_type=cubic:filter_size=4', 'common'),
    ('default-float', 48000, 44100, 2, 2, '', 'common'),
    ('fractional-float', 48000, 44100, 2, 2, 'tsf=fltp:phase_shift=3:exact_rational=0', 'linear'),
    ('double', 32000, 48000, 2, 2, 'tsf=dblp', 'common'),
    ('fractional-double', 48000, 44100, 2, 2, 'tsf=dblp:phase_shift=3:exact_rational=0', 'linear'),
    ('point-s16', 24000, 48000, 2, 2, 'tsf=s16p:filter_size=0:phase_shift=0', 'point'),
    ('point-s32', 24000, 48000, 2, 2, 'tsf=s32p:filter_size=0:phase_shift=0', 'point'),
    ('point-flt', 24000, 48000, 2, 2, 'tsf=fltp:filter_size=0:phase_shift=0', 'point'),
    ('point-dbl', 24000, 48000, 2, 2, 'tsf=dblp:filter_size=0:phase_shift=0', 'point'),
    ('fixed-s32', 44100, 48000, 2, 2, 'tsf=s32p', 'common'),
    ('fractional-s32', 48000, 44100, 2, 2, 'tsf=s32p:phase_shift=2:exact_rational=0', 'linear'),
    ('stock-same-rate', 48000, 48000, 2, 2, '', None),
]


def run(cmd, data=None, env=None, check=True):
    p = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    if check and p.returncode:
        raise AssertionError((str(cmd[0]), p.returncode, p.stderr.decode(errors='replace')))
    return p


def waveform(time, channel):
    return (channel-2)*793 + (4900+channel*379)*math.sin(2*math.pi*(197+37*channel)*time)


def fixture(rate, channels, width, n):
    pcm = bytearray()
    for i in range(n):
        for ch in range(channels):
            x = round(waveform(i/rate, ch))
            if i in (1, n//2, n-2):
                x = 32767 if (i+ch)%2 else -32768
            if width == 1:
                pcm.append(max(0,min(255, (x + 32768 + 128)//256)))
            else:
                pcm += struct.pack('<h', x)
    stream = io.BytesIO()
    with wave.open(stream,'wb') as w:
        w.setparams((channels, width, rate, 0, 'NONE', '')); w.writeframes(pcm)
    return stream.getvalue()


def trace(path, channels, mode=None, permit_excess=False):
    rows = [tuple(map(int, l.split())) for l in path.read_text().splitlines()] if path.exists() else []
    for row in rows:
        ordinal, ns, n, taps, phases, phase, frac, den, step, rem, linear, _, ok, used, nxt, tail = row
        assert ok and ordinal > 0
        absolute, expected_frac = divmod(phase*den + frac + n*(step*den + rem), den)
        assert (used,nxt,tail) == (*divmod(absolute,phases),expected_frac), row
        assert permit_excess or used <= ns
    assert len(rows)%channels == 0
    for i in range(0,len(rows),channels):
        assert all(r[1:] == rows[i][1:] for r in rows[i:i+channels])
    if mode:
        assert rows and any(r[10] == (mode=='linear') for r in rows), mode
    return {'calls':len(rows), 'common':sum(not r[10] for r in rows), 'linear':sum(r[10] for r in rows),
            'plane_frames':sum(r[2] for r in rows[::channels]), 'logical_excess_calls':sum(r[13]>r[1] for r in rows)}


def point_trace(path, channels, permit_excess=False):
    rows=[tuple(map(int,l.split())) for l in path.read_text().splitlines()] if path.exists() else []
    for i,r in enumerate(rows):
        ordinal,frames,cap,unit,index,frac,den,inc,ok,n,used,phase,tail=r
        assert ok and ordinal==i+1 and unit in (2,4,8)
        assert n==min(cap,(frames*den-frac+inc-1)//inc)
        expected,rem=divmod(frac+n*inc,den)
        assert (used,phase,tail)==(index+expected,0,rem)
        assert permit_excess or used<=frames
    assert len(rows)%channels==0
    for i in range(0,len(rows),channels):
        assert all(r[1:]==rows[i][1:] for r in rows[i:i+channels])
    return {'calls':len(rows),'plane_frames':sum(r[9] for r in rows[::channels]),
            'logical_excess_calls':sum(r[10]>r[1] for r in rows),'widths':sorted({r[3] for r in rows})}


def command(exe, src, rate, options, output='nut'):
    filter_arg = 'aresample=' + str(rate) + (':' + options if options else '')
    return [exe,'-nostdin','-v','error','-xerror','-filter_threads','1','-i',src,'-map','0:a:0',
            '-af',filter_arg,'-c:a','pcm_s16le','-f',output,'pipe:1']


def decode(root, target, data, work, stem, channels, rate):
    nut = work/(stem+'.nut'); nut.write_bytes(data)
    exe = root/target/'ffprobe'
    probe = json.loads(run([exe,'-v','error','-show_packets','-show_streams','-show_entries',
        'stream=sample_rate,channels,time_base:packet=pts,duration,size','-of','json',nut]).stdout)
    stream, = probe['streams']; assert int(stream['sample_rate'])==rate and stream['channels']==channels
    tb = Fraction(stream['time_base']); total=0; timeline=[]
    for p in probe['packets']:
        count = int(p['size']) // (channels*2)
        assert int(p['size']) == count*channels*2 and count>0
        assert int(p['pts']) * tb == Fraction(total,rate) and int(p['duration']) * tb == Fraction(count,rate), (p,total)
        timeline.append((int(p['pts']),int(p['duration']),count)); total+=count
    raw = run([root/target/'ffmpeg','-v','error','-i',nut,'-map','0:a:0','-c:a','copy','-f','s16le','pipe:1']).stdout
    assert len(raw)==total*channels*2
    return raw, timeline, total


def qualify_case(root, work, case, n=12371):
    name, in_rate, out_rate, channels, width, options, mode = case
    src = work/(name+'.wav'); src.write_bytes(fixture(in_rate,channels,width,n))
    baseline=None; receipt={}
    for transport in ('file','pipe'):
        for target in ('stock','vive','observed'):
            log=work/f'{name}-{transport}-{target}.trace'; log.unlink(missing_ok=True)
            stream = src.read_bytes() if transport=='pipe' else None
            trace_key='VIVE_SWR_POINT_TRACE' if mode=='point' else 'VIVE_SWR_TRACE'
            response=run(command(root/target/'ffmpeg', 'pipe:0' if stream else src, out_rate, options),
                         stream,{**os.environ,trace_key:str(log)})
            raw,timeline,frames=decode(root,target,response.stdout,work,f'{name}-{target}-{transport}',channels,out_rate)
            if baseline is None:
                baseline=(raw,timeline)
            assert (raw,timeline)==baseline, (name,target,transport)
            if target=='observed':
                stats=point_trace(log,channels) if mode=='point' else trace(log,channels,mode)
                assert stats['plane_frames']==(frames if mode else 0), (name,stats,frames)
                receipt[transport]=stats
    # At most one sample of choice remains at a finite filter endpoint; the
    # exact count, packet PTS and durations above must match stock everywhere.
    distance=abs(frames*in_rate-n*out_rate)
    assert distance < in_rate, (name,frames,n,in_rate,out_rate)
    samples=struct.unpack('<'+'h'*(len(raw)//2),raw)
    errors=[]
    for i in range(96,frames-96):
        if abs(i - (n//2)*out_rate/in_rate)<96: continue
        errors.extend(abs(samples[i*channels+ch]-waveform(i/out_rate,ch)) for ch in range(channels))
    max_error=max(errors)
    exact_cubic=0
    if name=='cubic-up':
        # Four-tap cardinal cubic at twofold upsampling has Q15 midpoint
        # weights (-2048,18432,18432,-2048) and 32767 at each original sample.
        with wave.open(str(src),'rb') as w:
            original=struct.unpack('<'+'h'*(channels*n), w.readframes(n))
        for i in range(2,frames-4):
            j=i//2
            for ch in range(channels):
                if i%2:
                    p0,p1,p2,p3=original[(j-1)*channels+ch:(j+3)*channels+ch:channels]
                    value=(-p0+9*p1+9*p2-p3+8)//16
                else:
                    value=(32767*original[j*channels+ch]+16384)//32768
                assert samples[i*channels+ch]==max(-32768,min(32767,value)), (i,ch,value)
                exact_cubic+=1
    if mode=='point':
        with wave.open(str(src),'rb') as w:
            original=struct.unpack('<'+'h'*(channels*n),w.readframes(n))
        assert all(samples[i*channels+ch]==original[(i//2)*channels+ch] for i in range(frames) for ch in range(channels))
    # U8 quantization alone can contribute half of a 256-unit bucket. A
    # noninterpolated coarse bank or point sampler also quantizes sample time.
    tolerance=270 if width==1 else (180 if mode=='point' else 120 if name=='discrete-six-channel' else 12)
    assert max_error<tolerance, (name,max_error,tolerance)
    return {'name':name,'input_hz':in_rate,'output_hz':out_rate,'channels':channels,'source_bytes_per_sample':width,
            'options':options,'branch':mode or 'stock','input_frames':n,'output_frames':frames,'packets':len(timeline),
            'pcm_bytes':len(raw),'exact_cubic_samples':exact_cubic,'max_interior_tone_error_s16':round(max_error,3),'trace':receipt}


def public_api(root,work,cc):
    all_runs={}; oracle={}; edge={}
    for target in ('stock','vive','observed'):
        cfg=root/target/'ffbuild/config.mak'
        flags=[]
        for l in cfg.read_text().splitlines():
            if l.startswith(('EXTRALIBS-swresample=', 'EXTRALIBS-avutil=')):
                flags.extend(shlex.split(l.split('=',1)[1]))
        libpath=[] if target=='stock' else ['-L'+str(root/('link-'+target))]
        exe=work/('api-'+target); src=root/('src-stock' if target=='stock' else 'src-vive')
        run([cc,'-std=c11','-O2','-I',root/target,'-I',src,HERE/'api_check.c',root/target/'libswresample/libswresample.a',
              root/target/'libavutil/libavutil.a',*libpath,*flags,'-o',exe])
        for rate,shift in ((11025,0),(11025,2),(8000,0)):
            rows=[list(map(int,l.split())) for l in run([exe,'overshoot',str(rate),str(shift)]).stdout.splitlines()]
            assert any(r[1]==-22 for r in rows) and rows[-1][1]==0
            key=f'{rate}/phase_shift={shift}'
            if target=='stock': edge[key]=rows
            else: assert rows==edge[key],(target,key)
        for point in (0,1):
            kind='point' if point else 'fir'
            for layout in (0,1):
                pcm=work/f'{target}-{kind}-{layout}.pcm'; log=work/f'{target}-{kind}-{layout}.api.trace'; log.unlink(missing_ok=True)
                key='VIVE_SWR_POINT_TRACE' if point else 'VIVE_SWR_TRACE'
                s=run([exe,str(layout),str(point),pcm],env={**os.environ,key:str(log)})
                rows=[tuple(map(int,l.split())) for l in s.stdout.splitlines()]
                assert rows[-1][2]==0 and rows[-1][3]*4==pcm.stat().st_size
                assert any(r[0]>0 and r[1]==0 and r[2]==0 for r in rows)
                raw=pcm.read_bytes()
                if kind not in oracle: oracle[kind]=(raw,rows)
                assert oracle[kind]==(raw,rows), (target,kind,layout)
                if target=='observed':
                    stats=point_trace(log,2) if point else trace(log,2,'linear')
                    all_runs.setdefault(kind,{})[str(layout)]={'callbacks':stats,'frames':rows[-1][3],
                        'public_calls':len(rows),'held_input_calls':sum(r[0]>0 and r[1]==0 for r in rows)}
    return {'input_samples_per_channel':8193,'layouts':['planar to packed','packed to planar'],
            'compensation':{'delta':7,'distance':109}, 'allocation_failure':'both internal paths preserved buffers and retried after AVERROR(ENOMEM)',
            'observed':all_runs,'overshoot_input_count_return_delay_pts':edge}


def refusal(root,work,positive,case):
    name, _, rate, ch, _, options, mode = next(c for c in CASES if c[0]==case)
    calls=next(c['trace']['pipe']['calls'] for c in positive if c['name']==name)
    ordinal=(calls//(2*ch))*ch+ch
    wav=(work/(name+'.wav')).read_bytes(); log=work/(name+'-refused.trace'); log.unlink(missing_ok=True)
    argv=command(root/'observed/ffmpeg','pipe:0',rate,options,'s16le')
    good=run(argv,wav).stdout
    control,log_key,status=(('VIVE_SWR_SHORT_POINT','VIVE_SWR_POINT_TRACE',8) if mode=='point' else ('VIVE_SWR_SHORT_CALL','VIVE_SWR_TRACE',12))
    bad=run(argv,wav,{**os.environ,log_key:str(log),control:str(ordinal)},check=False)
    rows=[list(map(int,l.split())) for l in log.read_text().splitlines()]
    assert bad.returncode and 0<len(bad.stdout)<len(good) and good.startswith(bad.stdout), (bad.returncode,len(bad.stdout),len(good))
    assert len(rows)==ordinal and rows[-1][0]==ordinal and rows[-1][status]==0 and all(r[status] for r in rows[:-1])
    return {'case':name,'shortened_call':ordinal,'returncode':bad.returncode,'output_prefix_bytes':len(bad.stdout),'complete_bytes':len(good),
            'diagnostic':[s.partition('] ')[2] for s in bad.stderr.decode(errors='replace').splitlines()[:2]]}


def one_tap_control(root,work):
    # These extreme ratios let the stock kernel report an advance beyond
    # its input. The registered caller must preserve the error without forming
    # that out-of-bounds pointer, in either the point or fractional branch.
    inp=fixture(48000,1,2,12371); proved=[]
    for rate,shift in ((11025,2),(11025,0),(8000,0)):
        outputs=[]; log=work/f'one-tap-{rate}-{shift}.trace'; log.unlink(missing_ok=True)
        key='VIVE_SWR_TRACE' if shift else 'VIVE_SWR_POINT_TRACE'
        options=f'tsf=s16p:filter_size=0:phase_shift={shift}:exact_rational=0'
        for target in ('stock','vive','observed'):
            result=run(command(root/target/'ffmpeg','pipe:0',rate,options,'s16le'),inp,{**os.environ,key:str(log)})
            outputs.append(result.stdout)
        assert outputs[0]==outputs[1]==outputs[2]
        stats=trace(log,1,permit_excess=True) if shift else point_trace(log,1,True)
        assert stats['logical_excess_calls']>0
        proved.append({'input_hz':48000,'output_hz':rate,'options':options,'stock_output_bytes':len(outputs[0]),'trace':stats})
    return proved


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--build',type=Path,required=True); cli.add_argument('--native',type=Path,required=True)
    cli.add_argument('--runtime',type=Path,required=True); cli.add_argument('--compiler-revision',required=True); cli.add_argument('--cc',default='cc'); cli.add_argument('--results',type=Path)
    a=cli.parse_args(); root=a.build.resolve();work=root/'evidence';work.mkdir(exist_ok=True)
    direct=kernel(work/'kernel',a.runtime.resolve(),a.native.resolve(),a.cc)
    cases=[qualify_case(root,work,c) for c in CASES]
    result={'ffmpeg':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1','compiler_and_runtime':a.compiler_revision,'host':{'system':platform.system(),'arch':platform.machine(),
            'cc':run([a.cc,'--version']).stdout.decode().splitlines()[0]},'kernel':direct,'cases':cases,
            'one_tap_control':one_tap_control(root,work),'public_api':public_api(root,work,a.cc),'refusal':[refusal(root,work,cases,n) for n in ('fractional-stereo','point-s16')]}
    output=json.dumps(result, indent=2)+'\n'
    if a.results: a.results.write_text(output)
    print(output)
