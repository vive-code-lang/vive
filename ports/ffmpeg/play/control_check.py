"""Observable SDL events, damaged inputs, and release of PCM while stdin remains open."""
import os
import struct
import subprocess
import time
from pathlib import Path

from check import clean, pcm_prefix, samples, shim_env, wave_file


def observe(exe, prefix, shim, dest, args, wire=None, events=None, extra=None):
    for ext in ('.raw','.tsv'):Path(str(dest)+ext).unlink(missing_ok=True)
    env=shim_env(prefix,shim,dest,events);env.update(extra or {})
    run=subprocess.run([exe,*args],input=wire,capture_output=True,timeout=8,env=env)
    clean(run.stderr);assert not run.stdout
    raw=Path(str(dest)+'.raw');ledger=Path(str(dest)+'.tsv')
    return run,raw.read_bytes() if raw.exists() else b'',ledger.read_text().splitlines() if ledger.exists() else []


def refusals(args,work):
    raw,pcm=samples(8000,1,2048,2);wav=wave_file(8000,1,2,raw)
    bad_float=bytearray(wav);bad_float[20:22]=(3).to_bytes(2,'little')
    bad_float[34:36]=(32).to_bytes(2,'little');bad_float[32:34]=(4).to_bytes(2,'little')
    fixtures=[('short-header',b'RIFF',[]),('bad-magic',b'XXXXX'+wav[5:],[]),
              ('unsupported-float',bytes(bad_float),[]),('missing-final-sample-byte',wav[:-1],[]),
              ('invalid-duration',wav,['-t','not-a-duration'])]
    rows=[]
    for name,data,options in fixtures:
        row={'name':name};path=work/(name+'.wav');path.write_bytes(data)
        for arm,exe in [('stock',args.stock),('vive',args.vive)]:
            run,output,ledger=observe(exe,args.sdl_prefix,args.shim,work/(name+'-'+arm),
                 ['-nodisp','-autoexit','-nostats','-v','error',*options,'-f','wav',str(path)])
            assert arm=='stock' or run.returncode!=0,(name,arm,run.stderr[-300:])
            if name in ('short-header','bad-magic','invalid-duration','no-audio-stream') or arm=='vive' and name=='unsupported-float':
                assert not any(output),(name,arm)
            row[arm]={'status':run.returncode,'device_opened':any(l.startswith('open ') for l in ledger),
                      'nonzero_audio':bool(any(output)),'diagnostic':bool(run.stderr.strip())}
        rows.append(row)
    path=work/'device.wav';path.write_bytes(wav);row={'name':'unavailable-SDL-audio-driver'}
    for arm,exe in [('stock',args.stock),('vive',args.vive)]:
        run,output,ledger=observe(exe,args.sdl_prefix,args.shim,work/('device-'+arm),
             ['-nodisp','-autoexit','-nostats','-v','error','-f','wav',str(path)],extra={'SDL_AUDIODRIVER':'unavailable-test-driver'})
        assert run.returncode!=0 and not any(output) and run.stderr,(arm,run.returncode)
        row[arm]={'status':run.returncode,'device_opened':bool(ledger),'diagnostic':True}
    return [*rows,row]


def live_pipe(args,work):
    rate=48000;channels=2;n=48000
    raw,pcm=samples(rate,channels,n,2);wire=wave_file(rate,channels,2,raw)
    # FFplay's AVIO probing consumes more than one tiny WAV packet. Give both
    # regular half-second prefixes so their callback can start before EOF.
    cut=44+len(raw)//2;rows={}
    for arm,exe in [('stock',args.stock),('vive',args.vive)]:
        dest=work/('live-'+arm)
        for ext in ('.raw','.tsv'):Path(str(dest)+ext).unlink(missing_ok=True)
        cmd=[exe,'-nodisp','-autoexit','-nostats','-v','error','-f','wav','-']
        p=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                           env=shim_env(args.sdl_prefix,args.shim,dest));capture=Path(str(dest)+'.raw')
        try:
            p.stdin.write(wire[:cut]);p.stdin.flush()
            start=time.monotonic();early=0
            while time.monotonic()-start<2:
                if capture.exists() and (b:=capture.read_bytes()).find(pcm[:64])>=0:
                    early=len(b)//(2*channels);break
                time.sleep(.015)
            assert p.poll() is None,(arm,p.returncode)
            p.stdin.write(wire[cut:]);p.stdin.close();p.stdin=None
            out,err=p.communicate(timeout=6);clean(err);assert p.returncode==0 and not out,(arm,err)
            rec=pcm_prefix(capture.read_bytes(),pcm,2*channels,4096 if arm=='stock' else 0)
            # Some builds of stock probe a nonseekable WAV all the way to EOF;
            # establish that distinction from actual SDL callback evidence.
            if arm=='vive': assert early>0
            rows[arm]=dict(open_writer=True,first_half_bytes=cut,device_frames_before_EOF=early,**rec)
        finally:
            if p.poll() is None: p.kill();p.communicate()
    return rows


def event_controls(args,work):
    result={};rate=8000;raw,pcm=samples(rate,1,16000,2);path=work/'interactive.wav';path.write_bytes(wave_file(rate,1,2,raw))
    for arm,exe in [('stock',args.stock),('vive',args.vive)]:
        # Windowed dummy video causes FFplay to accept audio pause/seek keys.
        extra=['-showmode','waves'] if arm=='stock' else []
        base=['-nostats','-v','error',*extra,'-f','wav',str(path)]
        control={}
        run,data,logs=observe(exe,args.sdl_prefix,args.shim,work/('pause-'+arm),base,
                              events='260:p,650:p,1000:q')
        assert run.returncode==0 and sum(l.startswith('event ') for l in logs)==3 and any(data),(arm,run.stderr[-300:])
        events=[int(l.split()[1]) for l in logs if l.startswith('event ')];callbacks=[]
        width=512*2
        for l in logs:
            if l.startswith('callback '):
                _,i,at,_,n=l.split();i=int(i);n=int(n);assert n==width
                callbacks.append((int(at),data[(i-1)*n:i*n]))
        # FFplay may keep calling SDL with silence. The checked player pauses the
        # device. Neither can submit new nonzero samples in the paused interior.
        interior=[buf for at,buf in callbacks if events[0]+90000<at<events[1]-20000]
        assert not any(any(b) for b in interior),(arm,len(interior))
        assert any(any(b) for at,b in callbacks if at>events[1]+90000)
        control['pause']={'paused_us':events[1]-events[0],'callbacks_inside':len(interior),'nonzero_inside':0,
                          'resumed_nonzero':True,'quit_status':run.returncode}
        # An exhausted player without -autoexit must remain in the event loop
        # until the explicitly injected SDL_QUIT, after the source duration.
        short=work/'short-interactive.wav';short.write_bytes(wave_file(rate,1,2,raw[:512*2]))
        run,data,logs=observe(exe,args.sdl_prefix,args.shim,work/('wait-eof-'+arm),
                ['-nodisp','-nostats','-v','error','-f','wav',str(short)],events='550:q')
        timer=[int(l.split()[1]) for l in logs if l.startswith('event ')];opened=[int(l.split()[1]) for l in logs if l.startswith('open ')]
        assert run.returncode==0 and len(timer)==len(opened)==1 and timer[0]-opened[0]>450000
        control['default_at_eof']={'nominal_audio_us':64000,'remained_open_until_quit_us':timer[0]-opened[0]}
        # A marked medium-length stream starts near ten seconds, then SDL Left
        # seeks back by ten. Both backend periods must carry their authored mark.
        marked=b''.join(struct.pack('<h',1000+(i//rate)*1000) for i in range(13*rate))
        long_file=work/'left.wav';long_file.write_bytes(wave_file(rate,1,2,marked))
        run,data,logs=observe(exe,args.sdl_prefix,args.shim,work/('left-'+arm),
                 ['-ss','10',*base[:-1],str(long_file)],events='260:l,900:q')
        vals=[v[0] for v in struct.iter_unpack('<h',data)]
        assert run.returncode==0 and 11000 in vals and 1000 in vals and vals.index(11000)<vals.index(1000),(arm,sorted(set(vals)),run.stderr)
        control['relative_left']={'start_seconds':10,'first_mark':11000,'postseek_mark':1000,'quit_status':0}
        result[arm]=control
    return result


def flac_seeks(args,work):
    from check import capture, HEADER
    import zlib
    _,pcm=samples(8000,2,4096,2);path=work/'flac2-file.flac';wire=path.read_bytes();records=[]
    for pipe in (False,True):
        for pos,argument in ((512,'0.064'),(3920,'0.49')):
            row={'transport':'pipe' if pipe else 'file','requested_sample':pos,'args':['-ss',argument]}
            for arm,exe in [('stock',args.stock),('vive',args.vive)]:
                dest=work/('flac-ss-'+str(pos)+'-'+arm+('-pipe' if pipe else '-file'))
                p,data,ledger,spec,_=capture(exe,arm=='stock','-' if pipe else str(path),wire if pipe else None,
                        'flac',['-ss',argument],args.sdl_prefix,args.shim,dest)
                assert p.returncode==0 and spec and not p.stdout
                first=pos
                if arm=='stock':
                    chunks=HEADER.findall(p.stderr);assert chunks
                    first=int(chunks[0][0]);expected=first
                    for t,r,n,checksum in chunks:
                        t,n=int(t),int(n);assert t==expected and int(r)==8000
                        assert int(checksum,16)==zlib.adler32(pcm[t*4:(t+n)*4],0)&0xffffffff
                        expected+=n
                    assert expected==4096 and first<=pos
                row[arm]={'first_sample':first,**pcm_prefix(data,pcm[first*4:],4,1024 if arm=='stock' else 0)}
            records.append(row)
    return records


def stalled_writer(args,work,video=False):
    if video:
        from video_check import y4m
        wire,planes,_=y4m(16,12,10,1,8)
        cut=wire.index(b'\n')+1+6+sum(map(len,planes[0]))+8
        flags=['-an','-f','yuv4mpegpipe']
    else:
        raw,_=samples(8000,1,16000,2);wire=wave_file(8000,1,2,raw)
        cut=44+4096;flags=['-nodisp','-f','wav']
    dest=work/('starved-'+('video' if video else 'audio'))
    for ext in ('.rgb','.raw','.tsv'):Path(str(dest)+ext).unlink(missing_ok=True)
    p=subprocess.Popen([args.vive,'-autoexit','-nostats','-v','error',*flags,'-'],stdin=subprocess.PIPE,
          stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=shim_env(args.sdl_prefix,args.shim,dest,'450:q'))
    try:
        p.stdin.write(wire[:cut]);p.stdin.flush()
        status=p.wait(timeout=3)
        assert not p.stdin.closed and status==0
        p.stdin.close();p.stdin=None
        stdout,stderr=p.communicate(timeout=3);clean(stderr);assert not stdout
        logs=Path(str(dest)+'.tsv').read_text().splitlines();expected='texture ' if video else 'callback '
        submitted=sum(l.startswith(expected) for l in logs)
        assert submitted>0 and any(l.startswith('event ') and l.endswith(' 1') for l in logs)
        return dict(wire_bytes=len(wire),submitted_before_stall=cut,SDL_callbacks_or_textures=submitted,
                    quit_after_ms=450,writer_open_at_player_exit=True,status=status)
    finally:
        if p.poll() is None:p.kill();p.communicate()


def public_clocks(args,work):
    import re
    audio=work/'pcm16-8000-1-file.wav';base=['-hide_banner','-nodisp','-autoexit','-stats','-f','wav',audio]
    actual=subprocess.run([args.vive,*base],capture_output=True,env=shim_env(args.sdl_prefix),check=True,timeout=5)
    clean(actual.stderr);assert not actual.stdout
    clocks=[float(x) for x in re.findall(rb'audio-clock (-?[0-9]+\.[0-9]+)',actual.stderr)]
    assert len(clocks)>=3 and -.129<=clocks[0]<0 and clocks[-1]>0 and clocks==sorted(clocks),clocks
    stock=subprocess.run([args.stock,*base],capture_output=True,env=shim_env(args.sdl_prefix),check=True,timeout=5)
    clean(stock.stderr);assert stock.stdout==b'\n'
    baseline=[float(x) for x in re.findall(rb'(?:^|\r|\n)\s*(-?[0-9]+\.[0-9]+)\s+',stock.stderr)]
    assert len(baseline)>=2 and baseline[-1]>0,stock.stderr[-300:]
    return dict(vive_audio_clock_seconds=clocks,stock_master_clock_seconds=baseline,
                SDL_period_samples=512,sample_rate=8000,nominal_samples=4096,
                stock_stdout_hex=stock.stdout.hex(),vive_stdout_hex=actual.stdout.hex())
