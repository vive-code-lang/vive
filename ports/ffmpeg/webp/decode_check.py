"""Check VP8L decoding against pinned FFmpeg, independent libwebp, and original RGBA bytes."""
import argparse
import io
import json
from pathlib import Path
import random
import sys
import tempfile

import PIL
from PIL import Image, features

sys.path.insert(0,str(Path(__file__).resolve().parent))
from build import HERE, ROOT, build
from check import FATE, PIN, TARGETS, direct_cases, indexed_cases, independent, refused as expect_refusal, run, stock_rgba
from decode_fixtures import valid, malformed


def patterns(w,h,kind):
    rnd=random.Random(145)
    palette=[rnd.randbytes(4) for _ in range(30)]
    result=bytearray()
    for y in range(h):
        for x in range(w):
            if kind=='palette': p=palette[(x//2+y//3)%len(palette)]
            elif kind=='gradient': p=bytes(((x*5+y*7)%256,(x*33-y*3)%256,(x//3+y*2)%256,0 if (x+y)%11==0 else 255))
            elif kind=='noise': p=rnd.randbytes(4)
            elif kind=='smooth': p=bytes((x*y%256,(x+y)%256,(x//4+y//4)%256,(x-y)%256))
            elif kind=='tiles': p=palette[rnd.randrange(8)] if (x//12+y//12)%3 else rnd.randbytes(4)
            else: p=bytes((5,7,9,0))
            result+=p
    return bytes(result)


def compare(cli,stock,temp,name,stream,expected=None):
    packet=temp/'input.webp';out=temp/'out.rgba'
    packet.write_bytes(stream);run(cli,'decode',packet,out)
    actual=out.read_bytes()
    assert run(cli,'decode','-','-',data=stream).stdout==actual,name
    ref=stock_rgba(stock,packet);assert stock_rgba(stock,data=stream)==ref==actual,name
    other=independent(stream)
    if name=='reversed-simple-pair':
        assert other!=actual and actual[1::4]==bytes((140,7,140,7)) and other[1::4]==bytes((7,140,7,140)),name
    else: assert other==actual,name
    if expected is not None: assert expected==actual,name
    return len(actual)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler-revision',help='Git revision used to build the Core compiler for this run')
    p.add_argument('--out',type=Path,required=True);p.add_argument('--reference',type=Path,required=True)
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--sanitize',action='store_true');p.add_argument('--results',type=Path)
    args=p.parse_args()
    reference=args.reference.resolve();stock=reference/'stock/ffmpeg'
    assert run(stock,'-version').stdout.startswith(b'ffmpeg version 8.1.1 ')
    cli=build(args.out.resolve(),args.native_c.resolve(),sanitize=args.sanitize)
    generated=[cli.parent/(s+'.c') for s in ('webp_transform_header','webp_entropy_header','webp_meta_count','webp_bank_info',
              'webp_groups','webp_pixels','webp_restore_color','webp_restore_predict','webp_restore_palette','webp_expand','webp_rgba','webp_info')]
    flags=['-std=c11','-O3','-I',ROOT/'core/runtime']
    if args.sanitize: flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    abi=cli.parent/'decode-abi-check';run('cc',*flags,HERE/'decode_abi_check.c',HERE/'decode.c',*generated,'-o',abi)
    total=0;fate=[];direct=[];handmade=[];external=[];refused=[]
    shapes=[(1,1),(9,13),(71,37),(292,251)]
    methods=(0,2,4,6)
    with tempfile.TemporaryDirectory(prefix='vive-vp8l-decode-') as tmp:
        temp=Path(tmp)
        for name in FATE:
            stream=(reference/'fate-suite/webp'/name).read_bytes()
            n=compare(cli,stock,temp,name,stream)
            stock_native=run(stock,'-v','error','-xerror','-f','webp_pipe','-i','pipe:0','-f','rawvideo','pipe:1',data=stream).stdout
            assert run(cli,'decode-argb','-','-',data=stream).stdout==stock_native,name
            total+=n;fate.append({'name':name,'rgba_bytes':n})
        for target in TARGETS:
            assert (reference/'stock/tests/data/fate'/(target+'.rep')).read_text().split(':')[:2]==[target,'0']
        for name,w,h,source,palette,pixels in (*direct_cases(),*indexed_cases()):
            pal=temp/'palette';pal.write_bytes(palette)
            stream=run(cli,'encode',w,h,'-','-',*([pal] if palette else []),data=source).stdout
            total+=compare(cli,stock,temp,name,stream,pixels);direct.append(name)
        for name,stream in valid():
            total+=compare(cli,stock,temp,name,stream);handmade.append(name)
        for w,h in shapes:
            for kind in ('palette','gradient','noise','smooth','tiles','transparent'):
                raw=patterns(w,h,kind);image=Image.frombytes('RGBA',(w,h),raw)
                for mode in methods:
                    out=io.BytesIO();image.save(out,format='WEBP',lossless=True,method=mode,exact=True)
                    name=f'{kind}-{w}x{h}-{mode}'
                    total+=compare(cli,stock,temp,name,out.getvalue(),raw);external.append(name)
        preserved=temp/'existing.rgba';good=(reference/'fate-suite/webp'/FATE[0]).read_bytes()
        for name,stream in malformed():
            preserved.write_bytes(b'keep output')
            for output in ('-',preserved):
                denied=run(cli,'decode','-',output,data=stream,check=False)
                expect_refusal(denied,1,'invalid lossless WebP input or I/O failure')
                assert not denied.stdout and preserved.read_bytes()==b'keep output',name
            run(abi,'invalid',data=stream);refused.append(name)
        run(abi,'short',data=good);run(abi,'alias',data=good)
        packet=temp/'source.webp';packet.write_bytes(good);alias=temp/'alias';alias.hardlink_to(packet)
        denied=run(cli,'decode',packet,alias,check=False)
        expect_refusal(denied,1,'invalid lossless WebP input or I/O failure')
        assert packet.read_bytes()==good
    record={'ffmpeg_revision':PIN,'ffmpeg_release':'8.1.1','core_revision':args.compiler_revision,
            'pillow':PIL.__version__,'libwebp':features.version('webp'),'sanitizers':args.sanitize,'raw_rgba_bytes':total,
            'fate':fate,'fate_targets':TARGETS,'fate_native_argb_compared':True,'direct_encoding_cases':len(direct),'libwebp_encoding_cases':len(external),
            'libwebp_encoding':{'dimensions':shapes,'methods':methods,'exact':True,'patterns':['palette','gradient','noise','smooth','tiles','transparent']},
            'controlled_vp8l_streams':handmade,'malformed_bitstreams_refused':refused,
            'independent_difference':{'case':'reversed-simple-pair','pinned_ffmpeg_green':[140,7,140,7],'vive_green':[140,7,140,7],'libwebp_green':[7,140,7,140]},
            'preserved_on_refusal':['RGBA destination','ARGB destination','written','existing named output','zero-byte stdout','short capacity','aliased source','aliased result']}
    if args.results: args.results.write_text(json.dumps(record,indent=2)+'\n')
    print(f'{len(fate)} FATE + {len(direct)} direct + {len(external)} independent + {len(handmade)} controlled decode cases; {len(refused)} malformed refusals, {total} RGBA bytes.')


if __name__=='__main__': main()
