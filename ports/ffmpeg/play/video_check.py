"""Actual decoder plane checksums and SDL BGR888 texture updates from both players."""
import re
import subprocess
import tempfile
import zlib
from pathlib import Path

from check import clean, shim_env

PLANE=re.compile(rb'n:\s*\d+ pts:\s*(-?\d+) .*?plane_checksum:\[([0-9A-Fa-f ]+)\]')


def y4m(w,h,fn,fd,frames,full=False,tagged=False,siting='jpeg'):
    head=f'YUV4MPEG2 W{w} H{h} F{fn}:{fd} Ip A1:1 C420{siting}'
    if full: head+=' XCOLORRANGE=FULL'
    prefix=(head+'\n').encode();wire=bytearray(prefix);planes=[];pts=[]
    for i in range(frames):
        frame=[]
        for p in range(3):
            width=w if not p else (w+1)//2;height=h if not p else (h+1)//2
            frame.append(bytes(17+(x*11+y*7+i*29+p*43) % 214 for y in range(height) for x in range(width)))
        size=sum(map(len,frame));pts.append((len(wire)-len(prefix))//(size+6));planes.append(frame)
        wire+=(f'FRAME Xseq={i}\n'.encode() if tagged else b'FRAME\n')+b''.join(frame)
    return bytes(wire),planes,pts


def video_checks(args,work,extended=False,*,only=()):
    rows=[]
    cases=[
        ('color',16,12,10,1,6,False,False,'jpeg',[],0,6),
        ('odd-full-range',17,13,24,1,7,True,False,'mpeg2',[],0,7),
        ('rational-rate',31,18,30000,1001,8,False,False,'jpeg',[],0,8),
        ('tagged',12,7,15,1,5,False,True,'jpeg',[],0,5),
        ('wide-aspect',19,12,12,1,5,False,False,'mpeg2',[],0,5),
        ('inclusive',16,12,10,1,6,False,False,'jpeg',['-t','0.1'],0,2),
        ('binary64-endpoint',16,12,10,1,6,False,False,'jpeg',['-t','0.3'],0,3),
        ('seek',16,12,10,1,6,False,False,'jpeg',['-ss','0.2'],1,6),
        ('seek-and-duration',16,12,10,1,6,False,False,'jpeg',['-ss','0.2','-t','0.1'],1,4),
        ('seek-end',16,12,10,1,5,False,False,'jpeg',['-ss','1.0'],5,5)]
    if extended:
        cases += [('explicit-limited',32,18,24,1,5,False,False,'mpeg2',[],0,5),
                  ('medium-raster',320,192,24,1,8,False,False,'jpeg',[],0,8),
                  ('large-full-raster',640,360,30,1,6,True,False,'mpeg2',[],0,6),
                  ('wide-plane',8193,2,24,1,3,False,False,'jpeg',[],0,3),
                  ('tall-plane',2,8193,24,1,3,True,False,'mpeg2',[],0,3)]
    for name,w,h,fn,fd,count,full,tagged,siting,opt,lo,hi in cases:
        if only and name not in only:
            continue
        wire,planes,pts=y4m(w,h,fn,fd,count,full,tagged,siting)
        if name=='wide-aspect':wire=wire.replace(b' A1:1 ',b' A2:1 ',1)
        if name=='explicit-limited':wire=wire.replace(b'C420mpeg2\n',b'C420mpeg2 XCOLORRANGE=LIMITED\n',1)
        src=work/(name+'.y4m');src.write_bytes(wire)
        for pipe in (False,True):
            row=dict(name=name,width=w,height=h,fps=[fn,fd],chroma='420'+siting,
                     range='full' if full else 'limited' if name=='explicit-limited' else 'unspecified',option_args=opt,tagged=tagged,
                     transport='pipe' if pipe else 'file',expected_pts=pts[lo:hi]);textures={};screens={}
            for arm,exe in [('stock',args.stock),('vive',args.vive)]:
                dest=work/(name+'-'+arm+('-pipe' if pipe else '-file'))
                for ext in ('.rgb','.screen','.tsv'):Path(str(dest)+ext).unlink(missing_ok=True)
                cmd=[exe,'-hide_banner','-an','-autoexit','-nostats','-v','info' if arm=='stock' else 'error']
                if arm=='stock': cmd+=['-vf','showinfo']
                cmd += [*opt,*(['-f','yuv4mpegpipe','-'] if pipe else [str(src)])]
                with tempfile.TemporaryFile() as log:
                    run=subprocess.run(cmd,input=wire if pipe else None,stdout=subprocess.PIPE,stderr=log,timeout=7,
                                       env={**shim_env(args.sdl_prefix,args.shim,dest),'VIVE_PLAY_READBACK':'1'})
                    log.seek(0);run.stderr=log.read()
                clean(run.stderr)
                assert run.returncode==0 and not run.stdout,(name,pipe,arm,run.returncode,run.stderr[-400:])
                if arm=='stock':
                    actual=PLANE.findall(run.stderr)
                    observed=[int(t) for t,_ in actual]
                    # At this exact duration boundary, contraction of ffplay's
                    # binary64 multiply/subtract changes admission by one packet.
                    if name=='seek-and-duration' and observed==pts[lo:hi-1]:
                        row['expected_pts']=observed
                    assert observed==row['expected_pts'],(name,pipe,observed,row['expected_pts'])
                    for (_t,sums),frame in zip(actual,planes[lo:hi]):
                        assert [int(v,16) for v in sums.split()]==[zlib.adler32(p,0)&0xffffffff for p in frame]
                image=Path(str(dest)+'.rgb');textures[arm]=image.read_bytes() if image.exists() else b''
                screen=Path(str(dest)+'.screen');screens[arm]=screen.read_bytes() if screen.exists() else b''
                ledger=Path(str(dest)+'.tsv');times=[];presents=[]
                if ledger.exists():
                    for l in ledger.read_text().splitlines():
                        if l.startswith('present '):
                            _,_,_,sw,sh=l.split();presents.append([int(sw),int(sh)]);continue
                        if not l.startswith('texture '):continue
                        _,_,ts,width,height,fmt,pitch=l.split()
                        assert [int(width),int(height),fmt]==[w,h,'SDL_PIXELFORMAT_BGR888'] and int(pitch)>=4*w
                        times.append(int(ts))
                count=len(row['expected_pts'])
                assert len(times)==count and len(textures[arm])==count*w*h*3,(name,pipe,arm,len(times),count)
                row[arm+'_texture_offsets_us']=[t-times[0] for t in times]
                if len(times)>=3:
                    expected=(row['expected_pts'][-1]-row['expected_pts'][0])*fd/fn*1e6
                    assert abs((times[-1]-times[0])-expected)<max(130000,expected*.35),(name,arm,times,expected)
                assert len(presents)==len(times) and sum(ww*hh*4 for ww,hh in presents)==len(screens[arm])
                row[arm+'_presented_size']=presents[0] if presents else None
            assert textures['stock']==textures['vive'],(name,pipe,'SDL texture pixels differ')
            assert screens['stock']==screens['vive'],(name,pipe,'reader-visible rendered RGBA pixels differ')
            row['exact_RGB_bytes']=len(textures['stock']);row['exact_display_RGBA_bytes']=len(screens['stock']);rows.append(row)
    return rows


def video_refusals(args,work):
    wire,_,_=y4m(16,12,10,1,4)
    variants=[('interlaced-profile',wire.replace(b' Ip ',b' It ')),
              ('higher-bit-depth',wire.replace(b'C420jpeg',b'C420p10')),
              ('bad-first-marker',wire.replace(b'FRAME\n',b'FRAMS\n',1)),
              ('short-last-picture',wire[:-1]),('missing-header-lf',wire.split(b'\n',1)[0])]
    rows=[]
    for name,src in variants:
        fi=work/(name+'.y4m');fi.write_bytes(src);res={'name':name}
        for arm,exe in [('stock',args.stock),('vive',args.vive)]:
            dest=work/(name+'-'+arm)
            for ext in ('.rgb','.tsv'):Path(str(dest)+ext).unlink(missing_ok=True)
            p=subprocess.run([exe,'-hide_banner','-nostats','-autoexit','-an','-v','error','-f','yuv4mpegpipe',fi],
                             capture_output=True,timeout=6,env=shim_env(args.sdl_prefix,args.shim,dest));clean(p.stderr)
            assert not p.stdout and (arm=='stock' or p.returncode!=0),(name,arm,p.returncode,p.stderr[-200:])
            tex=Path(str(dest)+'.tsv');n=sum(l.startswith('texture ') for l in tex.read_text().splitlines()) if tex.exists() else 0
            if arm=='vive': assert n==(3 if name=='short-last-picture' else 0),(name,n)
            res[arm]={'status':p.returncode,'textures_uploaded':n,'diagnostic':bool(p.stderr.strip())}
        rows.append(res)
    return rows
