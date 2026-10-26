"""Exercise the public image command and FFmpeg on streams which change geometry."""
import argparse
import json
import os
from pathlib import Path
import selectors
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import zlib

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
sys.path.insert(0,str(HERE.parent/'swscale'))
from check import FORMATS, pixels, row_bytes
from pipe_test import drain_while_feeding

KINDS={0:'pbm',2:'pgm',3:'pgm',4:'ppm',5:'ppm',1:'pam',6:'pam',7:'pam',8:'pam'}


def image(fmt,w,h,seed=0):
    sample=bytearray(pixels(fmt,w,h,False))
    for i in range(len(sample)):
        sample[i]^=(seed*43+i*7)&255
    if fmt in (0,2,3,4,5):
        kind=4 if fmt==0 else 5 if fmt in (2,3) else 6
        maximum=b'' if kind==4 else (b'65535\n' if fmt in (3,5) else b'255\n')
        return f'P{kind}\n{w} {h}\n'.encode()+maximum+sample
    if fmt==1:
        # PAM's BLACKANDWHITE wire stores one whole byte per binary pixel.
        stride=row_bytes(fmt,w)
        sample=bytes(((sample[y*stride+x//8]>>(7-x%8))&1) for y in range(h) for x in range(w))
    depth=4 if fmt==6 else 1 if fmt==1 else 2
    maximum=1 if fmt==1 else 65535 if fmt==8 else 255
    tupl='BLACKANDWHITE' if fmt==1 else 'RGB_ALPHA' if fmt==6 else 'GRAYSCALE_ALPHA'
    return f'P7\nWIDTH {w}\nHEIGHT {h}\nDEPTH {depth}\nMAXVAL {maximum}\nTUPLTYPE {tupl}\nENDHDR\n'.encode()+sample


def command(bin,codec,pix,input,output,size=None,mode=None,count=None,strict=False,stock=False,demux='image2pipe'):
    cmd=[bin,'-v','error','-y']
    if strict:cmd+=['-xerror']
    if stock:cmd+=['-filter_threads','1']
    cmd+=['-f',demux,'-c:v',codec,'-i',input]
    if size:cmd+=['-s',f'{size[0]}x{size[1]}']
    if mode:cmd+=['-sws_flags',mode]
    if count is not None:cmd+=['-frames:v',str(count)]
    if stock:cmd+=['-threads:v','1']
    return cmd+['-c:v','rawvideo','-pix_fmt',FORMATS[pix],'-f','rawvideo',output]


def execute(args,data=None):
    if data is None:
        r=subprocess.run(args,capture_output=True,timeout=25)
    else:
        with subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as child:
            out,err=drain_while_feeding(child,data)
            r=subprocess.CompletedProcess(args,child.returncode,out,err)
    for msg in (b'AddressSanitizer:',b'UndefinedBehaviorSanitizer:',b'runtime error:'):
        if msg in r.stderr:raise RuntimeError(r.stderr.decode())
    return r


def result(r,path,pipe):
    return (r.returncode,r.stdout if pipe else path.read_bytes() if path.exists() else b'')


def compare(work,app,ff,name,codec,pix,stream,expected_frames,size,mode,count=None,strict=False,expect_status=0,demux='image2pipe'):
    inp=work/(name+'.'+codec)
    inp.write_bytes(stream)
    outsize=row_bytes(pix,expected_frames[0])*expected_frames[1]*expected_frames[2]
    record=[]
    for pipe in (False,True):
        original=work/(name+'.stock.raw')
        candidate=work/(name+'.checked.raw')
        input_pipe=pipe and demux=='image2pipe'
        baseline=execute(command(ff,codec,pix,'pipe:0' if input_pipe else inp,'pipe:1' if pipe else original,size,mode,count,strict,True,demux),stream if input_pipe else None)
        checked=execute(command(app,codec,pix,'pipe:0' if input_pipe else inp,'pipe:1' if pipe else candidate,size,mode,count,strict,False,demux),stream if input_pipe else None)
        want=result(baseline,original,pipe)
        got=result(checked,candidate,pipe)
        if got!=want or want[0]!=expect_status or len(want[1])!=outsize:
            off=next((i for i,(a,b) in enumerate(zip(got[1],want[1])) if a!=b),None)
            raise AssertionError((name,'pipe' if pipe else 'file',got[0],want[0],len(got[1]),len(want[1]),outsize,off,checked.stderr[:240],baseline.stderr[:240]))
        record.append({'transport':('pipe' if input_pipe else 'named-file/stdout') if pipe else 'file','status':got[0],'bytes':len(got[1])})
    return {'name':name,'codec':codec,'pixel_format':FORMATS[pix],'filter':mode or 'default','target_size':size,'expected_output_frames':expected_frames,'checks':record}


def still(codec,w,h):
    raw=pixels(6,w,h,False)
    if codec=='qoi':
        body=b''.join(b'\xff'+raw[i:i+4] for i in range(0,len(raw),4))
        return b'qoif'+struct.pack('>IIBB',w,h,4,0)+body+b'\x00'*7+b'\x01'
    def chunk(tag,data):
        return struct.pack('>I',len(data))+tag+data+struct.pack('>I',zlib.crc32(tag+data))
    return b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,6,0,0,0))+chunk(
        b'IDAT',zlib.compress(b''.join(b'\0'+raw[y*w*4:(y+1)*w*4] for y in range(h))))+chunk(b'IEND',b'')


def live_pipe(app,first,second,want):
    args=command(app,'pgm',2,'pipe:0','pipe:1',(8,7),None,2)
    proc=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0)
    try:
        with selectors.DefaultSelector() as sel:
            sel.register(proc.stdout,selectors.EVENT_READ)
            seen=b''
            for wire in (first,second):
                proc.stdin.write(wire)
                length=len(seen)+56
                while len(seen)<length:
                    if not sel.select(5):raise RuntimeError('PNM withheld a complete frame before EOF')
                    data=os.read(proc.stdout.fileno(),length-len(seen))
                    if not data:raise RuntimeError('PNM closed stdout before the next complete frame')
                    seen+=data
                if seen!=want[:length]:raise AssertionError('wrong live PNM image')
        assert proc.wait(timeout=5)==0
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
        proc.stdin.close();proc.stdout.close();proc.stderr.close()
    return len(seen)


def suite(app,ff,work):
    records=[]
    for fmt in (0,2,3,4,5,6,7,8):
        dims=[(16,11),(9,7),(25,13)]
        payload=b''.join(image(fmt,*d,i) for i,d in enumerate(dims))
        for mode in (None,'neighbor','bilinear'):
            records.append(compare(work,app,ff,f'{FORMATS[fmt]}-shape-{mode}',KINDS[fmt],fmt,payload,
                                   (*dims[0],3),None,mode))
    records.append(compare(work,app,ff,'pam-mono-named','pam',1,image(1,17,9),(24,7,1),(24,7),None,demux='image2'))
    for fmt,to in ((2,2),(3,3),(4,4),(4,6),(6,4),(6,6),(8,8)):
        dims=[(17,9),(32,12)]
        wire=b''.join(image(fmt,*d,i) for i,d in enumerate(dims))
        for mode in ('neighbor','bilinear','bicubic'):
            records.append(compare(work,app,ff,f'{FORMATS[fmt]}-{FORMATS[to]}-size-{mode}',KINDS[fmt],to,
                                   wire,(11,7,2),(11,7),mode))
    first=image(2,8,7); second=image(2,11,9,1); third=image(2,3,5,2)
    records.append(compare(work,app,ff,'size-frame-cap','pgm',2,first+second+third,(8,7,2),None,None,2))
    # A damaged plain packet has an unambiguous boundary before a real size change.
    bad=b'P2\n3 2\n7\n8\n'
    records.append(compare(work,app,ff,'size-cfr-gap','pgm',2,first+bad+second,(8,7,3),None,None))
    records.append(compare(work,app,ff,'size-xerror','pgm',2,first+bad+second,(8,7,1),None,None,strict=True,expect_status=183))
    records.append(compare(work,app,ff,'single-file','pgm',2,first+second,(11,6,1),(11,6),None,demux='image2'))
    for codec in ('png','qoi'):
        wire=still(codec,17,9)
        for mode in (None,'neighbor'):
            records.append(compare(work,app,ff,f'{codec}-resize-{mode}',codec,6,wire,(23,13,1),(23,13),mode))
    live_ref=execute(command(ff,'pgm',2,'pipe:0','pipe:1',(8,7),None,2,stock=True),first+second)
    assert live_ref.returncode==0
    live=live_pipe(app,first,second,live_ref.stdout)
    # Cross-format gray→RGBA has different filtering from a two-pass composition.
    # Publishing the first valid frame must not manufacture pixels at the unsupported shape.
    mixed=execute(command(app,'pgm',6,'pipe:0','pipe:1'),first+second)
    prefix=execute(command(ff,'pgm',6,'pipe:0','pipe:1',count=1,stock=True),first)
    assert mixed.returncode!=0 and mixed.stdout==prefix.stdout
    return {'cases':records,'live_pipe_bytes_before_close':live,'unsupported_mixed_prefix_bytes':len(mixed.stdout)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cli',type=Path,required=True)
    p.add_argument('--stock',type=Path,required=True)
    p.add_argument('--sanitized-cli',type=Path)
    p.add_argument('--report',type=Path)
    args=p.parse_args()
    with TemporaryDirectory(prefix='vive-pnm-geometry-') as tmp:
        work=Path(tmp)
        results=suite(args.cli.resolve(),args.stock.resolve(),work)
        if args.sanitized_cli:
            other=suite(args.sanitized_cli.resolve(),args.stock.resolve(),work)
            assert other==results
    results['sanitized_cli_replay']=args.sanitized_cli is not None
    results['stock']=execute([args.stock,'-version']).stdout.decode().splitlines()[0]
    if args.report:args.report.write_text(json.dumps(results,indent=2)+'\n')
    print(len(results['cases']),'whole-file and open-pipe parity conditions; live output, cap, CFR and refusal checked')


if __name__=='__main__':main()
