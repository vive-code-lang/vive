"""Exercise a standalone VP8L encoder against FFmpeg and an independent libwebp decoder."""
import argparse
import io
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from PIL import Image, features
import PIL

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from build import ROOT, build
# prepare.py imports the upstream builder under its generic module name. Keep
# its fixture names here without importing that program into our build process.
FATE=('rgb_lossless.webp','rgb_lena_lossless.webp','rgba_lossless.webp','dual_transform.webp')
TARGETS=('webp-rgb-lossless','webp-rgb-lena-lossless','webp-rgb-lena-lossless-rgb24','webp-rgba-lossless','webp-rgb-lossless-palette-predictor')
PIN='239f2c733de417201d7ad3b3b8b0d9b63285b2b1'


def run(*cmd,data=None,check=True):
    result=subprocess.run(list(map(str,cmd)),input=data,capture_output=True,timeout=90)
    if check and result.returncode:
        raise RuntimeError(f'{cmd}: {result.returncode}: {result.stderr.decode(errors="replace")}')
    return result


def refused(result,status,diagnostic):
    stderr=result.stderr.decode(errors='replace')
    assert result.returncode==status,(result.returncode,stderr)
    assert diagnostic in stderr,stderr
    assert not any(marker in stderr for marker in ('AddressSanitizer','UndefinedBehaviorSanitizer',
                                                  'LeakSanitizer','runtime error:','ASan runtime')),stderr


def stock_rgba(exe,path=None,data=None):
    source=path if path else 'pipe:0'
    return run(exe,'-v','error','-xerror','-f','webp_pipe','-i',source,'-pix_fmt','rgba','-f','rawvideo','pipe:1',data=data).stdout


def independent(data):
    with Image.open(io.BytesIO(data)) as image:
        return image.convert('RGBA').tobytes()


def riff_chunk(kind,body,pad=0):
    return kind+struct.pack('<I',len(body))+body+(bytes([pad]) if len(body)&1 else b'')


def riff(chunks):
    body=b'WEBP'+b''.join(chunks)
    return b'RIFF'+struct.pack('<I',len(body))+body


def extension(w,h,flags):
    return riff_chunk(b'VP8X',bytes([flags,0,0,0])+(w-1).to_bytes(3,'little')+(h-1).to_bytes(3,'little'))


def direct_cases():
    rng=random.Random(174)
    for w,h in ((1,1),(1,19),(19,1),(2,3),(17,11),(97,41),(16384,1),(1,16384)):
        for pattern in ('solid','gray','planes','alpha','noise'):
            if (w==16384 or h==16384) and pattern!='solid': continue
            raw=bytearray()
            for y in range(h):
                for x in range(w):
                    if pattern=='solid': p=(23,45,67,0)
                    elif pattern=='gray': p=((x^y)&255,)*3+(255,)
                    elif pattern=='planes': p=((x*41+y*9)&255,27,(y*31+x)&255,255)
                    elif pattern=='alpha': p=(211,51,(x*17+y*71)&255,(0,1,127,254,255)[(x+y)%5])
                    else: p=tuple(rng.randrange(256) for _ in range(4))
                    raw.extend(p)
            yield f'rgba-{w}x{h}-{pattern}',w,h,bytes(raw),b'',bytes(raw)
    # Cover every literal value, each Huffman channel ordering and active alpha.
    raw=bytes(v for i in range(256) for v in (i,255-i,i^77,(i*41)&255))
    yield 'all-literals',256,1,raw,b'',raw


def indexed_cases():
    for colors in (1,2,3,4,5,16,17,64,255,256):
        pal=bytes(v for i in range(colors) for v in ((17*i+211)&255,(96-i)&255,(127*i+13)&255,(0,1,99,254,255)[i%5]))
        for w,h in ((1,1),(3,2),(13,9),(33,7)):
            ids=bytes((x*11+y*31)%colors for y in range(h) for x in range(w))
            expected=b''.join(pal[4*i:4*i+4] for i in ids)
            yield f'indexed-{colors}-{w}x{h}',w,h,ids,pal,expected


def one(cli,stock,tmp,name,w,h,src,palette,pixels):
    raw=tmp/(name+'.raw'); raw.write_bytes(src)
    target=tmp/(name+'.webp'); table=tmp/'palette.rgba';table.write_bytes(palette)
    args=[table] if palette else []
    run(cli,'encode',w,h,raw,target,*args)
    stream=target.read_bytes()
    assert run(cli,'encode',w,h,'-','-',*args,data=src).stdout==stream,name
    info=json.loads(run(cli,'info','-',data=stream).stdout)
    assert info['width']==w and info['height']==h and info['payload']==20,name
    assert info['alpha_hint']==int(any(a<255 for a in (palette or pixels)[3::4])),name
    assert stock_rgba(stock,target)==pixels and stock_rgba(stock,data=stream)==pixels,name
    assert independent(stream)==pixels,name
    # First transform flag/type and palette count are laid out in the first 11 bits.
    first=int.from_bytes(stream[25:27],'little')
    assert (first&1)==bool(palette),name
    if palette: assert first&7==7 and ((first>>3)&255)+1==len(palette)//4,name
    return dict(case=name,width=w,height=h,colors=len(palette)//4,bytes=len(stream),rgba_bytes=len(pixels))


def topology(cli,stock,tmp):
    source=bytes.fromhex('03298300beef9801ff8912ff01025845')
    simple=run(cli,'encode',2,2,'-','-',data=source).stdout
    n=struct.unpack_from('<I',simple,16)[0];image=simple[20:20+n]
    frame=riff_chunk(b'VP8L',image);extras=[riff_chunk(b'JUNK',b'odd'),riff_chunk(b'jUnK',b'')]
    good={'simple':simple,'unknown-trailing':riff([frame,*extras]),'unknown-leading':riff([*extras,frame]),
          'extended':riff([extension(2,2,16),frame]),
          'extended-metadata':riff([extension(2,2,60),riff_chunk(b'ICCP',b'profile'),*extras,frame,riff_chunk(b'EXIF',b'metadata'),riff_chunk(b'XMP ',b'x')])}
    for name,data in good.items():
        f=tmp/(name+'.webp');f.write_bytes(data)
        info=json.loads(run(cli,'info',f).stdout);assert (info['width'],info['height'])==(2,2)
        assert stock_rgba(stock,f)==source,(name,'stock')
        if name=='unknown-leading':
            try: independent(data)
            except OSError: pass
            else: raise AssertionError('this libwebp accepted the leading extension')
        else: assert independent(data)==source,(name,'libwebp')
    malformed={
        'bad-form':b'RIFX'+simple[4:], 'bad-webp':simple[:8]+b'WAVE'+simple[12:],
        'partial-riff':simple[:11], 'declared-short':simple[:4]+struct.pack('<I',len(simple)-9)+simple[8:],
        'trailing-data':simple+b'abcdef','truncated-final':simple[:-1], 'no-image':riff(extras),
        'wrong-vp8l-magic':riff([riff_chunk(b'VP8L',b'!'+image[1:])]),
        'invalid-version':riff([riff_chunk(b'VP8L',image[:4]+bytes([image[4]|32])+image[5:])]),
        'empty-vp8l-entropy':riff([riff_chunk(b'VP8L',image[:5])]),'double-image':riff([frame,frame]),
        'lost-pad':riff([frame,riff_chunk(b'JUNK',b'odd')[:-1]]),'nonzero-pad':riff([frame,riff_chunk(b'JUNK',b'odd',9)]),
        'oversized-chunk':riff([b'JUNK'+struct.pack('<I',0xffffffff)+b'123',frame]),
        'vp8x-not-first':riff([extras[0],extension(2,2,16),frame]),'duplicate-vp8x':riff([extension(2,2,16),extension(2,2,16),frame]),
        'mismatched-canvas':riff([extension(3,2,16),frame]),'nonzero-vp8x-reserved':riff([extension(2,2,128),frame]),
        'wrong-vp8x-size':riff([riff_chunk(b'VP8X',b'\0'*9),frame]),
        'unflagged-exif':riff([extension(2,2,16),frame,riff_chunk(b'EXIF',b'x')]),'missing-exif':riff([extension(2,2,24),frame]),
        'duplicate-exif':riff([extension(2,2,24),frame,riff_chunk(b'EXIF',b'x'),riff_chunk(b'EXIF',b'y')]),
        'late-icc':riff([extension(2,2,48),frame,riff_chunk(b'ICCP',b'data')]),
        'external-alpha':riff([extension(2,2,16),riff_chunk(b'ALPH',b'\0'),frame]),
        'lossy-vp8':riff([riff_chunk(b'VP8 ',b'ignored')]),'animation':riff([extension(2,2,18),riff_chunk(b'ANIM',b'\0'*6),frame]),
        'nested-frame':riff([frame,riff_chunk(b'ANMF',b'\0'*16)])}
    for name,data in malformed.items():
        p=run(cli,'info','-',data=data,check=False)
        refused(p,1,'invalid lossless WebP input or I/O failure')
        assert not p.stdout,name
    # info promises container structure only; a syntactically framed VP8L
    # payload still needs an entropy decoder to discover the cut-off stream.
    short=riff([riff_chunk(b'VP8L',image[:6])]);assert run(cli,'info','-',data=short).returncode==0
    return list(good),list(malformed)


def upstream(cli,stock,reference,tmp):
    rows=[]
    for name in FATE:
        f=reference/'fate-suite/webp'/name;stream=f.read_bytes();meta=json.loads(run(cli,'info',f).stdout)
        rgba=stock_rgba(stock,f);assert independent(stream)==rgba,name
        row=one(cli,stock,tmp,'fate-'+f.stem,meta['width'],meta['height'],rgba,b'',rgba)
        row['original_bytes']=len(stream);rows.append(row)
    for name in TARGETS:
        assert (reference/'stock/tests/data/fate'/(name+'.rep')).read_text().split(':')[:2]==[name,'0']
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    parser.add_argument('--reference',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True);parser.add_argument('--sanitize',action='store_true');parser.add_argument('--results',type=Path)
    args=parser.parse_args();tmp=args.out.resolve();tmp.mkdir(parents=True,exist_ok=True);reference=args.reference.resolve();stock=reference/'stock/ffmpeg'
    assert run(stock,'-version').stdout.decode().splitlines()[0].startswith('ffmpeg version 8.1.1 ')
    assert features.check('webp')
    cli=build(tmp,args.native_c.resolve(),sanitize=args.sanitize)
    flags=['-std=c11','-O3','-I',ROOT/'core/runtime']
    if args.sanitize: flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    abi=tmp/'abi-check';run('cc',*flags,HERE/'abi_check.c',tmp/'webp_plan.c',tmp/'webp_encode.c',tmp/'webp_info.c','-o',abi);run(abi)
    with tempfile.TemporaryDirectory(prefix='vive-webp-') as temp:
        work=Path(temp);raw=[one(cli,stock,work,*case) for case in direct_cases()];indexed=[one(cli,stock,work,*case) for case in indexed_cases()]
        valid,invalid=topology(cli,stock,work);fate=upstream(cli,stock,reference,work)
        foreign=[]
        for method in (0,4,6):
            w,h=41,19
            source=bytes(v for y in range(h) for x in range(w) for v in ((17*x+y)&255,(7*y+x)&255,(x^y)&255,(0,31,255)[(x+y)%3]))
            packet=io.BytesIO();Image.frombytes('RGBA',(w,h),source).save(packet,format='WEBP',lossless=True,exact=True,method=method)
            encoded=packet.getvalue();name=f'libwebp-method-{method}'
            assert independent(encoded)==source and stock_rgba(stock,data=encoded)==source
            info=json.loads(run(cli,'info','-',data=encoded).stdout);assert (info['width'],info['height'])==(w,h)
            foreign.append(one(cli,stock,work,name,w,h,source,b'',source))
        palette=work/'invalid-table';output=work/'preserve.webp';sentinel=b'prior file';denied=[]
        for name,w,h,src,table in [('short-rgba',2,1,b'1234',None),('extra-rgba',1,1,b'12345',None),('zero-width',0,1,b'1234',None),
                                   ('over-limit',16385,1,b'',None),('index-oob',2,1,b'\0\2',b'12345678'),('palette-empty',1,1,b'\0',b''),
                                   ('palette-partial',1,1,b'\0',b'12345'),('palette-257',1,1,b'\0',bytes(1028))]:
            extra=[]
            if table is not None:palette.write_bytes(table);extra=[palette]
            for dest in (output,'-'):
                output.write_bytes(sentinel);p=run(cli,'encode',w,h,'-',dest,*extra,data=src,check=False)
                status=2 if name in ('zero-width','over-limit') else 1
                diagnostic='usage: vive-webp encode' if status==2 else 'invalid lossless WebP input or I/O failure'
                refused(p,status,diagnostic)
                assert not p.stdout and output.read_bytes()==sentinel,name
            denied.append(name)
        raw_path=work/'original.rgba';raw_path.write_bytes(b'abcd'); alias=work/'same-file.webp';alias.hardlink_to(raw_path)
        r=run(cli,'encode',1,1,raw_path,alias,check=False)
        refused(r,1,'invalid lossless WebP input or I/O failure')
        assert raw_path.read_bytes()==b'abcd'
    report=dict(ffmpeg_revision=PIN,ffmpeg_release='8.1.1',pillow=PIL.__version__,independent_libwebp=features.version('webp'),
                sanitized=args.sanitize,rgba=raw,indexed=indexed,upstream_lossless_fate=fate,upstream_targets=list(TARGETS),
                external_libwebp_reencodes=foreign,valid_riff=valid,libwebp_refused_topology=['unknown-leading'],
                refused_riff=invalid,invalid_encoder_inputs_preserved=denied,abi_sentinels=True,source_alias_refused=True)
    if args.results:args.results.write_text(json.dumps(report,indent=2)+'\n')
    print(f'VP8L passed {len(raw)} RGBA + {len(indexed)} indexed + {len(fate)} FATE pixel re-encodes, {len(valid)} valid and {len(invalid)} rejected RIFF topologies, {len(denied)} refusal inputs.')


if __name__=='__main__': main()
