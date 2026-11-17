"""Compare registered ALAC packets, cookies, AVFrame inputs and retained public outputs."""
import argparse,json,os,platform,random,shlex,struct,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link
from alac.decoder.fixtures import OFFSETS

def client(ff, exe, archive=None, obj=None):
    src = (ff / "src").resolve()
    cmd = client_link(ff)
    objects = [obj] if obj else []
    if platform.system() == "Darwin":
        names = ("ff_alloc_packet", "av_mallocz", "av_freep")
        for name in ("alacenc", "lpc", "avcodec", "options"):
            source = src / "libavcodec" / (name + ".c")
            target = "libavcodec/" + name + ".o"
            lines = subprocess.check_output(["make", "-snW", str(source), "V=1", target],
                                            cwd=ff, text=True)
            recipe = shlex.split(next(line for line in lines.splitlines()
                                 if " -o " + target + " " in line))
            output = exe.with_name(exe.name + "-" + name + ".o")
            recipe[recipe.index("-o")+1] = output
            recipe[recipe.index("-MF")+1] = output.with_suffix(".d")
            hooks = names if name in ("alacenc", "lpc") else ("av_freep",)
            recipe[1:1] = ["-D" + symbol + "=__wrap_" + symbol for symbol in hooks]
            subprocess.run(recipe, cwd=ff, check=True)
            objects.append(output)
    else:
        cmd.append("-Wl,--wrap=ff_alloc_packet,--wrap=av_mallocz,--wrap=av_freep")
    i = cmd.index("ffprobe_g")
    cmd[i:i+1] = [exe, "-std=c11", "-D_DARWIN_C_SOURCE", "-I", ff, "-I", src,
                  HERE / "api.c", *objects]
    if archive:
        if "-lvive_alac_encode" in cmd:
            cmd[cmd.index("-lvive_alac_encode")] = str(archive)
        else:
            cmd.append(archive)
    subprocess.run([*cmd, "-lm"], cwd=ff, check=True)
    return exe


def records(wire):
    rows=[];p=0
    while p<len(wire):
        n=int.from_bytes(wire[p:p+4],'big');p+=4;assert p+n<=len(wire);rows.append(wire[p:p+n]);p+=n
    assert p==len(wire);return rows

def frames(depth,ch,counts,profile='music'):
    r=random.Random(0xACAC+ch);result=[];interleaved=[]
    for j,n in enumerate(counts):
        planes=[];pcm=[]
        for c in range(ch):
            samples=[]
            for i in range(n):
                if profile=='silence':v=0
                elif profile=='noise':v=r.randrange(-(1<<(depth-1)),1<<(depth-1))
                else:
                    t=(i+j*71)%991;v=(t*t*3+t*(c+3)*31+(i//17)*(i%31)+c*73)%(1<<depth)-(1<<(depth-1))
                samples.append(v)
            pcm.append(samples)
            fmt='h' if depth==16 else 'i';planes.append(b''.join(struct.pack('<'+fmt,v if depth==16 else v<<8) for v in samples))
        result.append((n,planes));interleaved.append(b''.join((v&((1<<depth)-1)).to_bytes(depth//8,'little') for group in zip(*pcm) for v in group))
    return result,b''.join(interleaved)

def apple_order(pcm,depth,channels):
    # Apple exposes element order. FFmpeg exposes AVChannelLayout order.
    unit=depth//8;stride=unit*channels;out=bytearray(len(pcm))
    for wire,channel in enumerate(OFFSETS[channels-1]):
        for b in range(unit):out[wire*unit+b::stride]=pcm[channel*unit+b::stride]
    return bytes(out)

def run(exe,depth,ch,level,data,mode='direct',orders=(4,6),fault='none',requested=None,unsafe=False,**env):
    argv=[exe,str(depth),str(ch),str(level),str(orders[0]),str(orders[1]),mode,fault,str(requested if requested is not None else depth)]
    wire=b''.join(struct.pack('>I',n)+b''.join(p) for n,p in data)+b'\xff'*4
    p=subprocess.run(argv,input=wire,capture_output=True,timeout=60,env=dict(os.environ,**env))
    if unsafe:return dict(rc=p.returncode,stdout=len(p.stdout),notes=p.stderr.decode(errors='replace')[-1800:])
    if p.returncode:raise AssertionError((argv,p.returncode,p.stderr.decode(errors='replace')[-2000:]))
    ev={k:[] for k in ('OPEN','ALLOC','PACKET','CALL','DRAIN','CLOSE','RELEASE')};notes=[]
    for line in p.stderr.decode(errors='replace').splitlines():
        k=line.split()
        if k and k[0] in ev:ev[k[0]].append(tuple(map(int,k[1:])))
        elif k:notes.append(line.split('] ',1)[-1])
    return records(p.stdout),ev,notes

def digest(result):
    pk,ev,notes=result;return dict(open=ev['OPEN'][0],records=[len(x) for x in pk],alloc=ev['ALLOC'],packet=ev['PACKET'],calls=ev['CALL'],drain=ev['DRAIN'],close=ev['CLOSE'][0],release=ev['RELEASE'][0],notes=notes)

def suite(a):
    apps=[client(ff,ff/'alac-encoder-api') for ff in (a.build/'stock',a.build/'vive',a.hooks or a.build/'hooks/vive')]
    result={k:[] for k in ('positive','profiles','option','fenv','fault','physical','hook','resize')}
    def equal(*args,**kw):
        vals=[run(app,*args,**kw) for app in apps];assert vals[0]==vals[1]==vals[2],(args[:3],kw,[digest(x) for x in vals]);return vals[0]
    for depth in (16,24):
        for ch in range(1,9):
            data,pcm=frames(depth,ch,(4096,4096,127));pcm=apple_order(pcm,depth,ch);
            for level in (0,1,2):
                for mode in ('direct','public'):
                    pk,ev,notes=equal(depth,ch,level,data,mode=mode);assert not notes,(depth,ch,level,mode,notes)
                    assert len(pk)==6 and len(pk[0])==36 and pk[1]==pk[-2] and pk[-1]==data[0][1][0] and all(x[3] for x in ev['CALL'])
                    if a.apple:
                        apple=b''.join(struct.pack('>I',len(v))+v for v in pk[:4]);source_pcm=subprocess.check_output([a.apple],input=apple);assert source_pcm==pcm,(depth,ch,level,mode,len(source_pcm),len(pcm),source_pcm[:32].hex(),pcm[:32].hex())
                    result['positive'].append(dict(depth=depth,ch=ch,level=level,mode=mode,**digest((pk,ev,notes))))
    for depth in (16,24):
        for profile in ('silence','noise'):
            for ch in (1,2,6,8):
                data,pcm=frames(depth,ch,(4096,31),profile);pcm=apple_order(pcm,depth,ch);pk,ev,notes=equal(depth,ch,2,data,orders=(1,30));assert pk[1]==pk[-2]
                if a.apple:assert subprocess.check_output([a.apple],input=b''.join(struct.pack('>I',len(v))+v for v in pk[:3]))==pcm
                result['profiles'].append(dict(depth=depth,ch=ch,profile=profile,**digest((pk,ev,notes))))
    data,_=frames(24,2,(4096,127));
    for level,orders,requested in ((-1,(4,6),0),(-2,(4,6),16),(99,(4,6),24),(1,(30,1),24),(0,(1,30),24),(2,(1,1),24),(2,(30,30),24)):
        pk,ev,note=equal(24,2,level,data,orders=orders,requested=requested)
        assert (ev['OPEN'][0][0]==-22)==(orders[1]<orders[0]);result['option'].append(dict(level=level,orders=orders,requested=requested,**digest((pk,ev,note))))
    x86 = platform.machine() in ("x86_64", "AMD64")
    for cpu in (("0", "sse2", "avx2") if x86 else ("0",)):
        for mode in (("nearest","down","up","zero","ftz","daz") if x86 else ("nearest","down","up","zero")):
            pk,ev,notes=equal(24,2,2,data,ALAC_CPU=cpu,ALAC_FENV=mode);assert len(pk)==5;result['fenv'].append(dict(cpu=cpu,rounding=mode,**digest((pk,ev,notes))))
    for depth in (16,24):
        data,_=frames(depth,2,(4096,127,127));
        for mode in ('direct','public'):
            for fault in ('cookie','window','packet','outputbefore','outputafter'):
                z=equal(depth,2,2,data,mode=mode,fault=fault);ev=z[1]
                if fault in ('cookie','window'):assert ev['OPEN'][0][0]==-12
                elif fault=='packet' or mode=='public':assert any(-12 in x[1:3] for x in ev['CALL']),(fault,mode,digest(z))
                result['fault'].append(dict(depth=depth,mode=mode,fault=fault,**digest(z)))
            for fault in ('physical','packetphysical'):
                zz=[run(app,depth,2,2,data,mode=mode,fault=fault) for app in apps[1:]];assert zz[0]==zz[1];ev=zz[0][1]
                assert any(-542398533 in x[1:3] for x in ev['CALL']),(depth,mode,fault,digest(zz[0]));result['physical'].append(dict(depth=depth,mode=mode,fault=fault,**digest(zz[0])))
            for hook in ('COOKIE_SHORT','INPUT_SHORT','WINDOW_SHORT','WORK_SHORT','PACKET_SHORT'):
                z=run(apps[2],depth,2,2,data,mode=mode,**{'VIVE_ALAC_ENC_'+hook:'1'});ev=z[1]
                assert ev['OPEN'][0][0]==-542398533 or any(-542398533 in x[1:3] for x in ev['CALL']),(hook,mode,digest(z))
                result['hook'].append(dict(depth=depth,mode=mode,hook=hook,**digest(z)))
            zz=[run(app,depth,2,2,data,mode=mode,fault='resize') for app in apps[1:]];assert zz[0]==zz[1]
            assert any(-12 in x[1:3] for x in zz[0][1]['CALL']);baseline=run(apps[0],depth,2,2,data,mode=mode,fault='resize',unsafe=True)
            result['resize'].append(dict(depth=depth,mode=mode,native=baseline,checked=digest(zz[0])))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--build',type=Path,required=True);p.add_argument('--report',type=Path,required=True);p.add_argument('--apple',type=Path);p.add_argument('--hooks',type=Path);a=p.parse_args();rows=suite(a);a.report.write_text(json.dumps(rows,indent=2)+'\n');print({k:len(v) for k,v in rows.items()})
