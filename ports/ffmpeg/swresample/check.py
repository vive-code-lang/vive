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
    ('stock-float', 48000, 44100, 2, 2, '', None),
    ('stock-point', 24000, 48000, 2, 2, 'tsf=s16p:filter_size=0:phase_shift=0', None),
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


def trace(path, channels, mode=None):
    rows = [tuple(map(int, l.split())) for l in path.read_text().splitlines()] if path.exists() else []
    for row in rows:
        ordinal, ns, n, taps, phases, phase, frac, den, step, rem, linear, _, ok, used, nxt, tail = row
        assert ok and ordinal > 0
        absolute, expected_frac = divmod(phase*den + frac + n*(step*den + rem), den)
        assert (used,nxt,tail) == (*divmod(absolute,phases),expected_frac), row
        assert used <= ns
    assert len(rows)%channels == 0
    for i in range(0,len(rows),channels):
        assert all(r[1:] == rows[i][1:] for r in rows[i:i+channels])
    if mode:
        assert rows and any(r[10] == (mode=='linear') for r in rows), mode
    return {'calls':len(rows), 'common':sum(not r[10] for r in rows), 'linear':sum(r[10] for r in rows),
            'plane_frames':sum(r[2] for r in rows[::channels])}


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
            response=run(command(root/target/'ffmpeg', 'pipe:0' if stream else src, out_rate, options),
                         stream,{**os.environ,'VIVE_SWR_TRACE':str(log)})
            raw,timeline,frames=decode(root,target,response.stdout,work,f'{name}-{target}-{transport}',channels,out_rate)
            if baseline is None:
                baseline=(raw,timeline)
            assert (raw,timeline)==baseline, (name,target,transport)
            if target=='observed':
                stats=trace(log,channels,mode)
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
    if name=='stock-point':
        with wave.open(str(src),'rb') as w:
            original=struct.unpack('<'+'h'*(channels*n),w.readframes(n))
        assert all(samples[i*channels+ch]==original[(i//2)*channels+ch] for i in range(frames) for ch in range(channels))
    # U8 quantization alone can contribute half of a 256-unit bucket. A
    # noninterpolated coarse bank or point sampler also quantizes sample time.
    tolerance=270 if width==1 else (180 if name=='stock-point' else 120 if name=='discrete-six-channel' else 12)
    assert max_error<tolerance, (name,max_error,tolerance)
    return {'name':name,'input_hz':in_rate,'output_hz':out_rate,'channels':channels,'source_bytes_per_sample':width,
            'options':options,'branch':mode or 'stock','input_frames':n,'output_frames':frames,'packets':len(timeline),
            'pcm_bytes':len(raw),'exact_cubic_samples':exact_cubic,'max_interior_tone_error_s16':round(max_error,3),'trace':receipt}


def public_api(root,work,cc):
    all_runs={}; oracle=None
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
        for layout in (0,1):
            pcm=work/f'{target}-{layout}.pcm'; log=work/f'{target}-{layout}.api.trace'; log.unlink(missing_ok=True)
            s=run([exe,str(layout),pcm],env={**os.environ,'VIVE_SWR_TRACE':str(log)})
            rows=[tuple(map(int,l.split())) for l in s.stdout.splitlines()]
            assert rows[-1][2]==0 and rows[-1][3]*4==pcm.stat().st_size
            raw=pcm.read_bytes()
            if oracle is None: oracle=raw, rows
            assert oracle==(raw,rows), (target,layout)
            if target=='observed': all_runs[str(layout)]=trace(log,2,'linear')
    return {'input_samples_per_channel':8193,'output_samples_per_channel':rows[-1][3], 'convert_calls_per_layout':len(rows),
            'layouts':['planar to packed','packed to planar'], 'compensation':{'delta':7,'distance':109},
            'allocation_failure':'all three av_max_alloc(128) runs returned AVERROR(ENOMEM), preserved output, retried same context successfully',
            'observed':all_runs}


def refusal(root,work,positive):
    name, _, rate, ch, _, options, _ = next(c for c in CASES if c[0]=='fractional-stereo')
    calls=next(c['trace']['pipe']['calls'] for c in positive if c['name']==name)
    ordinal=(calls//(2*ch))*ch+ch
    wav=(work/(name+'.wav')).read_bytes(); log=work/'refused.trace'; log.unlink(missing_ok=True)
    argv=command(root/'observed/ffmpeg','pipe:0',rate,options,'s16le')
    good=run(argv,wav).stdout
    bad=run(argv,wav,{**os.environ,'VIVE_SWR_TRACE':str(log),'VIVE_SWR_SHORT_CALL':str(ordinal)},check=False)
    rows=[list(map(int,l.split())) for l in log.read_text().splitlines()]
    assert bad.returncode and 0<len(bad.stdout)<len(good) and good.startswith(bad.stdout), (bad.returncode,len(bad.stdout),len(good))
    assert len(rows)==ordinal and rows[-1][0]==ordinal and rows[-1][12]==0 and all(r[12] for r in rows[:-1])
    return {'case':name,'shortened_call':ordinal,'returncode':bad.returncode,'output_prefix_bytes':len(bad.stdout),'complete_bytes':len(good),
            'diagnostic':[s.partition('] ')[2] for s in bad.stderr.decode(errors='replace').splitlines()[:2]]}


def one_tap_control(root,work):
    # The stock one-tap fractional downsampler can advance past the block it
    # was given. It is outside the FIR entry; preserve its behavior exactly.
    inp=fixture(48000,1,2,12371); options='tsf=s16p:filter_size=0:phase_shift=2:exact_rational=0'
    outputs=[]; log=work/'one-tap.trace'; log.unlink(missing_ok=True)
    for target in ('stock','vive','observed'):
        p=run(command(root/target/'ffmpeg','pipe:0',11025,options,'s16le'),inp,
              {**os.environ,'VIVE_SWR_TRACE':str(log)})
        outputs.append(p.stdout)
    assert outputs[0]==outputs[1]==outputs[2] and not log.exists()
    return {'input_hz':48000,'output_hz':11025,'options':options,'stock_output_bytes':len(outputs[0]),'checked_calls':0}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--build',type=Path,required=True); cli.add_argument('--native',type=Path,required=True)
    cli.add_argument('--runtime',type=Path,required=True); cli.add_argument('--compiler-revision',required=True); cli.add_argument('--cc',default='cc'); cli.add_argument('--results',type=Path)
    a=cli.parse_args(); root=a.build.resolve();work=root/'evidence';work.mkdir(exist_ok=True)
    direct=kernel(work/'kernel',a.runtime.resolve(),a.native.resolve(),a.cc)
    cases=[qualify_case(root,work,c) for c in CASES]
    result={'ffmpeg':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1','compiler_and_runtime':a.compiler_revision,'host':{'system':platform.system(),'arch':platform.machine(),
            'cc':run([a.cc,'--version']).stdout.decode().splitlines()[0]},'kernel':direct,'cases':cases,
            'one_tap_control':one_tap_control(root,work),'public_api':public_api(root,work,a.cc),'refusal':refusal(root,work,cases)}
    output=json.dumps(result, indent=2)+'\n'
    if a.results: a.results.write_text(output)
    print(output)
