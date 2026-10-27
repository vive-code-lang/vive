"""Compare a complete native VP8 keyframe against pinned FFmpeg and independent libwebp YUV."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import urllib.request

sys.path.insert(0,str(Path(__file__).resolve().parent))
from build import HERE, ROOT, build

FFMPEG='239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
LIBWEBP='4fa21912338357f89e4fd51cf2368325b59e9bd9'


def run(cmd,data=None,success=True):
    p=subprocess.run(list(map(str,cmd)),input=data,capture_output=True,timeout=120)
    if success and p.returncode: raise RuntimeError((cmd,p.returncode,p.stderr.decode(errors='replace')))
    return p


def chunks(image):
    pos=12
    while pos+8<=len(image):
        count=int.from_bytes(image[pos+4:pos+8],'little')
        yield image[pos:pos+4],image[pos+8:pos+8+count]
        pos+=8+count+(count&1)


def riff(items):
    body=b'WEBP'+b''.join(kind+struct.pack('<I',len(data))+data+(b'\0' if len(data)&1 else b'') for kind,data in items)
    return b'RIFF'+struct.pack('<I',len(body))+body


def pixels(w,h,kind,alpha=False):
    r=random.Random(w*109+h)
    data=bytearray()
    for y in range(h):
        for x in range(w):
            if kind=='solid': rgb=(31,93,177)
            elif kind=='noise':rgb=(r.randrange(256),r.randrange(256),r.randrange(256))
            elif kind=='edges': rgb=tuple(((x//(3+i)+y//(1+i))%2)*180+9*i for i in range(3))
            elif kind=='diagonal':rgb=tuple((i*47+5*x+3*y+(x-y)**2)%256 for i in range(3))
            else:rgb=((x*11+y*2)%256,(x*3-y*7)%256,(x*2+y*5)%256)
            opacity=(x*19+y*31)%256 if alpha else 255
            data.extend((*rgb,opacity))
    return bytes(data)


def fetch(path,url):
    if not path.exists():
        with urllib.request.urlopen(url) as r: path.write_bytes(r.read())
    return path.read_bytes()


def stock_yuv(ff,src,fmt):
    return run([ff,'-v','error','-xerror','-f','webp_pipe','-i',src if isinstance(src,Path) else 'pipe:0','-pix_fmt',fmt,'-f','rawvideo','pipe:1'],
               None if isinstance(src,Path) else src).stdout


def matched(cli,ff,control,work,name,encoded):
    path=work/'input.webp';target=work/'frame.yuv';path.write_bytes(encoded)
    info=json.loads(run([cli,'info','webp','-','-'],encoded).stdout)
    w,h=info['width'],info['height'];fmt='yuva420p' if info['alpha'] else 'yuv420p'
    expected=stock_yuv(ff,encoded,fmt);assert expected==stock_yuv(ff,path,fmt),name
    actual=run([cli,'decode','webp','-','-'],encoded).stdout
    run([cli,'decode','webp',path,target])
    if actual!=expected or actual!=target.read_bytes():
        (work/(name+'.webp')).write_bytes(encoded)
        offset=next((i for i,(a,b) in enumerate(zip(actual,expected)) if a!=b),None)
        raise AssertionError((name,w,h,offset,len(actual),len(expected)))
    independent=run([control,'yuv'],encoded).stdout
    if independent!=expected:
        raise AssertionError((name,'libwebp/pinned FFmpeg YUV disagreement',next(i for i,(a,b) in enumerate(zip(independent,expected)) if a!=b)))
    raw=dict(chunks(encoded))[b'VP8 ']
    assert run([cli,'decode','raw','-','-'],raw).stdout==expected[:w*h+2*((w+1)//2)*((h+1)//2)],name
    return {'name':name,'width':w,'height':h,'pixel_format':fmt,'raw_bytes':len(actual)}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True,type=Path)
    p.add_argument('--reference',required=True,type=Path);p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--core-revision',help='Git revision of the supplied nativeC')
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true');p.add_argument('--results',type=Path)
    p.add_argument('--fate-dir',type=Path,help='directory containing the original FATE WebP inputs')
    p.add_argument('--generated-only',action='store_true',help='run the generated corpus without the two FATE inputs')
    p.add_argument('--limit',type=int,help='maximum generated cases for a focused development pass')
    a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    cli=build(out,a.native_c.resolve(),a.cc,a.sanitize,a.runtime.resolve())
    reference=a.reference.resolve();ff=reference/'stock-enc/ffmpeg';install=reference/'webp-install'
    assert run([ff,'-version']).stdout.startswith(b'ffmpeg version 8.1.1 ')
    control=out/'libwebp-oracle';run([a.cc,'-std=c11','-O2','-I',install/'include',HERE/'fixture.c',install/'lib/libwebp.a',install/'lib/libsharpyuv.a','-lm','-o',control])
    cases=[];corpus=out/'fixtures';corpus.mkdir(exist_ok=True)
    if not a.generated_only:
        for name in ('rgb_q80.webp','rgba_q80.webp'):
            encoded=(a.fate_dir/name).read_bytes() if a.fate_dir else fetch(corpus/name,'https://fate-suite.ffmpeg.org/webp/'+name)
            cases.append(matched(cli,ff,control,corpus,name,encoded))
    shapes=((1,1),(1,33),(33,1),(7,11),(16,16),(17,19),(48,31),(79,65))
    families=('solid','gradient','edges','diagonal','noise')
    count=0
    for w,h in shapes:
        for j,kind in enumerate(families):
            if a.limit is not None and count>=a.limit: break
            alpha=kind in ('gradient','edges')
            q=(9,35,61,81,98)[j];method=(0,1,4,5,6)[j]
            opts=[control,'encode',w,h,q,method,j%4,j%2,(0,19,54,77,100)[j],1+(j%4)]
            encoded=run(opts,pixels(w,h,kind,alpha)).stdout
            name=f'{w}x{h}-{kind}-q{q}-m{method}-p{j%4}'
            cases.append(matched(cli,ff,control,corpus,name,encoded));count+=1
    refusals=[]
    sample=run([control,'encode',48,31,61,4,2,1,54,3],pixels(48,31,'noise')).stdout
    packet=dict(chunks(sample))[b'VP8 '];target=corpus/'previous';target.write_bytes(b'keep')
    for name,raw in [('truncated-frame-tag',packet[:2]),('invalid-version',bytes([packet[0]|14])+packet[1:]),
                     ('bad-key-signature',packet[:3]+b'bad'+packet[6:]),('zero-width',packet[:6]+b'\0\0'+packet[8:]),
                     ('control-outside',b'\xf0\xff\xff'+packet[3:]),('control-truncation',packet[:15]),('last-token-truncated',packet[:len(packet)//2])]:
        for dest in ('-',target):
            v=run([cli,'decode','raw','-',dest],raw,False)
            assert v.returncode==1 and b'invalid or unsupported VP8 input' in v.stderr and not v.stdout and target.read_bytes()==b'keep',name
            assert not any(t in v.stderr for t in (b'AddressSanitizer',b'UndefinedBehaviorSanitizer',b'runtime error:',b'LeakSanitizer')),name
        refusals.append(name)
    report={'core_revision':a.core_revision,'ffmpeg_revision':FFMPEG,'libwebp_revision':LIBWEBP,
            'cc':run([a.cc,'--version']).stdout.decode().splitlines()[0],'sanitizers':a.sanitize,
            'fate_inputs':[] if a.generated_only else ['rgb_q80.webp','rgba_q80.webp'],
            'keyframes':cases,'refused':refusals,'raw_pixels_bytes':sum(f['raw_bytes'] for f in cases)}
    if a.results:a.results.write_text(json.dumps(report,indent=2)+'\n')
    print(f'{len(cases)} keyframes, {report["raw_pixels_bytes"]} native YUV(A) bytes, {len(refusals)} transactional refusal cases.')


if __name__=='__main__': main()
