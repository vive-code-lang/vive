"""Compare real SDL playback with independent samples and the pinned FFplay executable."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import time
import zlib

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
STOCK_REV='239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
SDL_REV='5d249570393f7a37e037abf22cd6012a4cc56a71'
HEADER=re.compile(rb' n:\d+ pts:(-?\d+) pts_time:\S+ .*?fmt:s16 .*?rate:(\d+) nb_samples:(\d+) checksum:([0-9A-Fa-f]+)')


def samples(rate,channels,n,width):
    # Give the two channels independent trajectories and avoid periodic sine ambiguities.
    values=[((17*i+7*c)%111-55 if width==1 else (83*i+61*c)%30001-15000)
            for i in range(n) for c in range(channels)]
    raw=b''.join((v+128).to_bytes(1,'little') if width==1 else
                 ((v<<(8*(width-2)))+((i*13)&((1<<(8*(width-2)))-1))).to_bytes(width,'little',signed=True)
                 for i,v in enumerate(values))
    pcm=b''.join(struct.pack('<h',v*256 if width==1 else v) for v in values)
    return raw,pcm


def wave_file(rate,channels,width,raw,kind='RIFF',junk=False):
    align=channels*width
    if kind=='RIFX':
        fmt=struct.pack('>HHIIHH',1,channels,rate,rate*align,align,width*8)
        wire=b''.join(raw[i:i+width][::-1] for i in range(0,len(raw),width))
        body=b'fmt '+struct.pack('>I',len(fmt))+fmt+b'data'+struct.pack('>I',len(wire))+wire+bytes(len(wire)%2)
        return b'RIFX'+struct.pack('>I',len(body)+4)+b'WAVE'+body
    fmt=struct.pack('<HHIIHH',1,channels,rate,rate*align,align,width*8)
    def chunk(key,data):
        return key+struct.pack('<I',len(data))+data+bytes(len(data)%2)
    payload=chunk(b'fmt ',fmt)+(chunk(b'JUNK',b'abcde') if junk else b'')
    data=(chunk(b'data',raw) if kind=='RIFF' else
          b'data'+struct.pack('<I',0xffffffff)+raw+bytes(len(raw)%2))
    if kind=='RIFF': return b'RIFF'+struct.pack('<I',len(payload)+len(data)+4)+b'WAVE'+payload+data
    total=12+36+len(payload)+len(data)
    ds=struct.pack('<QQQI',total-8,len(raw),len(raw)//align,0)
    return kind.encode()+b'\xff'*4+b'WAVE'+chunk(b'ds64',ds)+payload+data


def clean(stderr):
    for needle in (b'ERROR: AddressSanitizer',b'UndefinedBehaviorSanitizer:',b'runtime error:',b'LeakSanitizer'):
        if needle in stderr: raise AssertionError(stderr.decode(errors='replace'))


def shim_env(prefix,shim=None,dest=None,events=None):
    env=dict(os.environ,SDL_AUDIODRIVER='dummy',SDL_VIDEODRIVER='dummy',SDL_RENDER_DRIVER='software',
             DYLD_LIBRARY_PATH=str(prefix/'lib'),LD_LIBRARY_PATH=str(prefix/'lib'))
    if shim:
        env['DYLD_INSERT_LIBRARIES' if sys.platform=='darwin' else 'LD_PRELOAD']=str(shim)
        env['VIVE_PLAY_CAPTURE']=str(dest)
    if events: env['VIVE_PLAY_EVENTS']=events
    return env


def capture(exe, stock, src, wire, fmt, opt, prefix, shim, dest, events=None):
    for suffix in ('.raw','.tsv'): Path(str(dest)+suffix).unlink(missing_ok=True)
    cmd=[exe,'-hide_banner','-nodisp','-autoexit','-nostats','-v','info' if stock else 'error']
    if stock: cmd+=['-af','aformat=sample_fmts=s16,ashowinfo']
    cmd += [*opt,*(['-f',fmt] if fmt else []),src]
    with tempfile.TemporaryFile() as log:
        t0=time.monotonic_ns()
        p=subprocess.run(cmd,input=wire,stdout=subprocess.PIPE,stderr=log,timeout=8,
                         env=shim_env(prefix,shim,dest,events))
        elapsed=time.monotonic_ns()-t0
        log.seek(0);p.stderr=log.read()
    clean(p.stderr)
    raw=Path(str(dest)+'.raw');ledger=Path(str(dest)+'.tsv')
    rows=ledger.read_text().splitlines() if ledger.exists() else []
    opened=next((r.split() for r in rows if r.startswith('open ')),None)
    device=[opened[3],*map(int,opened[4:])] if opened else None
    return p,raw.read_bytes() if raw.exists() else b'',rows,device,elapsed/1e6


def pcm_prefix(recorded, expected, align, permitted_loss):
    # The decoder may start while the SDL device is sending initial silence.
    if not expected:
        assert not any(recorded)
        return dict(source_frames=0,matched_frames=0,missing_tail_frames=0)
    anchor=expected[:min(len(expected),16*align)]
    pos=recorded.find(anchor)
    if pos<0:
        assert len(expected)<=permitted_loss*align and not any(recorded),(len(expected),recorded[:24])
        return dict(source_frames=len(expected)//align,matched_frames=0,missing_tail_frames=len(expected)//align)
    assert pos%align==0 and not any(recorded[:pos])
    end=0
    while end<min(len(expected),len(recorded)-pos) and expected[end]==recorded[pos+end]:
        end+=1
    # A single low zero byte can coincide with the first silence byte at the end.
    end-=end%align
    assert not any(recorded[pos+end:]),(pos,end,recorded[pos+end:pos+end+12],expected[end:end+12])
    loss=(len(expected)-end)//align
    assert loss<=permitted_loss,(len(expected),len(recorded),end,loss,permitted_loss)
    return dict(source_frames=len(expected)//align,matched_frames=end//align,missing_tail_frames=loss,
                initial_silence_frames=pos//align,callback_frames=len(recorded)//align)


def audio_case(work, ncase, rate, channels, frames, width, opts, begin, end,
              fmt='wav',container='RIFF',pipe=False,volume=100):
    raw,pcm=samples(rate,channels,frames,width)
    wire=wave_file(rate,channels,width,raw,container,junk=True)
    if container=='RIFX':
        # The pinned WAVE demuxer reads the chunk headers big-endian but
        # selects PCM_S16LE. Its compatibility result byte-swaps the authored
        # values in this genuine big-endian RIFX fixture.
        assert width==2
        pcm=b''.join(raw[i:i+2][::-1] for i in range(0,len(raw),2))
    path=work/(ncase+'.'+fmt)
    if fmt=='flac':
        p=subprocess.run([str(ARGS.encoder),'-v','error','-y','-f',{1:'u8',2:'s16le',3:'s24le',4:'s32le'}[width],
                '-ar',str(rate),'-ac',str(channels),'-i','pipe:0','-c:a','flac','-f','flac',str(path)],
                input=raw,capture_output=True,check=True)
        wire=path.read_bytes()
    else:
        path.write_bytes(wire)
    chbytes=2*channels
    expected=pcm[begin*chbytes:end*chbytes]
    if volume!=100:
        gain=max(0,min(128,volume*128//100))
        expected=b''.join(struct.pack('<h',int(v[0]*gain/128)) for v in struct.iter_unpack('<h',expected))
    out={}
    for arm,exe in [('stock',ARGS.stock),('vive',ARGS.vive)]:
        p,data,rows,spec,_=capture(exe,arm=='stock','-' if pipe else str(path),wire if pipe else None,fmt if pipe else None,
                opts,ARGS.sdl_prefix,ARGS.shim,work/(ncase+'-'+arm))
        assert p.returncode==0 and spec and not p.stdout,(ncase,arm,p.returncode,p.stderr[-300:])
        period=max(512,2*(1<<max(0,(rate//30).bit_length()-1)))
        assert spec==['dummy',rate,channels,period,0x8010],(ncase,spec)
        if arm=='stock':
            chunks=[(int(a),int(r),int(n),int(c,16)) for a,r,n,c in HEADER.findall(p.stderr)]
            starts=begin
            for pos,sr,num,checksum in chunks:
                assert pos==starts and sr==rate,(ncase,pos,starts)
                assert checksum==zlib.adler32(pcm[pos*chbytes:(pos+num)*chbytes],0)&0xffffffff,(ncase,pos)
                starts+=num
            assert starts==end,(ncase,starts,end,p.stderr[-500:])
            out['stock_decoded']=[[pos,num] for pos,_,num,_ in chunks]
        out[arm]=pcm_prefix(data,expected,chbytes,period*2 if arm=='stock' else 0)
        out[arm]['callbacks']=sum(r.startswith('callback ') for r in rows)
        out[arm]['sdl_spec']=spec
    return dict(name=ncase,input_format=fmt,container=container,sample_width_bits=8*width,transport='pipe' if pipe else 'file',
                option_args=opts,selected_frames=[begin,end],**out)


def main():
    global ARGS
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--stock',required=True,type=Path);ap.add_argument('--vive',required=True,type=Path)
    ap.add_argument('--encoder',required=True,type=Path,help='pinned FFmpeg encoder for FLAC controls only')
    ap.add_argument('--sdl-prefix',required=True,type=Path);ap.add_argument('--report',type=Path)
    ap.add_argument('--out',type=Path);ap.add_argument('--cc',default='cc')
    ap.add_argument('--sanitize',action='store_true',help='link the direct ABI test against an already ASan/UBSan-built player')
    ap.add_argument('--video',action='store_true',help='verify the optional Y4M/software renderer')
    ARGS=ap.parse_args()
    for k in ('stock','vive','encoder','sdl_prefix'):
        setattr(ARGS,k,getattr(ARGS,k).resolve())
    with tempfile.TemporaryDirectory(prefix='vive-ffplay-') as tmp:
        work=(ARGS.out or Path(tmp)).resolve();work.mkdir(exist_ok=True,parents=True)
        ARGS.shim=work/('capture.dylib' if sys.platform=='darwin' else 'capture.so')
        link=[ARGS.cc,'-O2','-shared','-fPIC','-I',ARGS.sdl_prefix/'include/SDL2',HERE/'capture.c',
              '-L',ARGS.sdl_prefix/'lib','-lSDL2','-Wl,-rpath,'+str(ARGS.sdl_prefix/'lib'),'-o',ARGS.shim]
        if sys.platform!='darwin':link.append('-ldl')
        subprocess.run(link,check=True)
        banner=subprocess.check_output([ARGS.stock,'-version'],env=shim_env(ARGS.sdl_prefix),text=True).splitlines()[0]
        assert banner.startswith('ffplay version 8.1.1 ')
        rows=[]
        for width,ch,rate,n in ((1,1,8000,4096),(2,1,8000,4096),(3,2,8000,4096),(4,2,48000,8192),(2,3,44100,8192)):
            for pipe in (False,True):
                rows.append(audio_case(work,f'pcm{8*width}-{rate}-{ch}-'+('pipe' if pipe else 'file'),
                                       rate,ch,n,width,[],0,n,pipe=pipe))
        for mode,opt,lo,hi in (
                ('seek',['-ss','00:00:00.064'],512,4096),
                ('submicro',['-ss','0.0001875'],1,4096),
                ('seek-zero-window',['-ss','64000us','-t','0'],512,1024),
                ('inclusive-packet',['-t','64ms'],0,1024),
                ('seek-eof',['-ss','0.512'],4096,4096),
                ('seek-beyond',['-ss','1'],3584,4096)):
            for pipe in (False,True):
                rows.append(audio_case(work,mode+('-pipe' if pipe else '-file'),8000,1,4096,2,opt,lo,hi,pipe=pipe))
        rows.append(audio_case(work,'unaligned-eof',48000,2,14477,2,[],0,14477))
        rows.append(audio_case(work,'volume-50',8000,2,4096,2,['-volume','50'],0,4096,volume=50))
        for kind in ('RF64','BW64'):
            for pipe in (False,True):
                rows.append(audio_case(work,kind+('-pipe' if pipe else '-file'),8000,1,4096,2,[],0,4096,container=kind,pipe=pipe))
        for pipe in (False,True):
            rows.append(audio_case(work,'RIFX'+('-pipe' if pipe else '-file'),8000,1,4096,2,[],0,4096,container='RIFX',pipe=pipe))
        for width in (2,3):
            for pipe in (False,True):
                rows.append(audio_case(work,'flac'+str(width)+('-pipe' if pipe else '-file'),8000,2,4096,width,[],
                                       0,4096,fmt='flac',pipe=pipe))
        direct=work/'clock-check'
        direct_entries=['audio_layout','audio_tick','audio_drain','allowed','event_range',
                        'seek_frame','wave_seek_bound','duration']
        if ARGS.video: direct_entries+=['video_stamp','video_seek_tick']
        clocks=[ARGS.vive.parent/('play_'+name+'.o') for name in direct_entries]
        subprocess.run([ARGS.cc,'-std=c11',*(['-DVIVE_PLAY_VIDEO'] if ARGS.video else []),
            *(['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if ARGS.sanitize else []),
            HERE/'clock_check.c',*clocks,'-lm','-o',direct],check=True)
        clock_run=subprocess.run([direct],capture_output=True,check=True);clean(clock_run.stderr)
        from control_check import refusals,live_pipe,event_controls,flac_seeks,stalled_writer,public_clocks
        version=subprocess.check_output([ARGS.vive,'-version'],env=shim_env(ARGS.sdl_prefix),text=True).strip()
        report=dict(player_version=version,stock_revision=STOCK_REV,stock_banner=banner,SDL_version='2.32.10',SDL_revision=SDL_REV,
                    source_input='authored integer PCM, original WAV wrappers and actual stock FLAC encoding',
                    callback_capture='same real SDL dummy callback before audio-backend delivery',audio=rows,
                    clock_abi=clock_run.stdout.decode().strip(),public_clocks=public_clocks(ARGS,work),sanitized_checked_player=ARGS.sanitize,
                    refusals=refusals(ARGS,work),live_pipe=live_pipe(ARGS,work),
                    event_controls=event_controls(ARGS,work),compressed_start_seek=flac_seeks(ARGS,work),
                    stalled_audio_quit=stalled_writer(ARGS,work),physical_audio_device_exercised=False)
        if ARGS.video:
            from video_check import video_checks,video_refusals
            checked='checked planar RGB' in version
            report['video']=video_checks(ARGS,work,extended=checked)
            if checked:
                from color_check import checked_color
                report['color_route']=checked_color(ARGS,work)
            report['video_refusals']=video_refusals(ARGS,work)
            report['stalled_video_quit']=stalled_writer(ARGS,work,video=True)
            report['physical_display_exercised']=False
        text=json.dumps(report,indent=2)+'\n'
        if ARGS.report: ARGS.report.write_text(text)
        else: print(text,end='')


if __name__=='__main__':
    main()
