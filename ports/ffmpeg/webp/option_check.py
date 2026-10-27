"""Compare the independent single-frame encoder entry with actual FFmpeg/libwebp option selection."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import PIN, refused, run, stock_rgba
from decode_check import patterns
from prepare_encoder import LIBWEBP


def native_bytes(rgba,fmt):
    pixels=[rgba[i:i+4] for i in range(0,len(rgba),4)]
    order={'rgba':(0,1,2,3),'bgra':(2,1,0,3),'argb':(3,0,1,2),'abgr':(3,2,1,0),'rgb24':(0,1,2),'bgr24':(2,1,0),'gray':(1,)}
    if fmt!='pal8': return bytes(pixel[i] for pixel in pixels for i in order[fmt])
    pal=list(dict.fromkeys(pixels))
    assert len(pal)<=256
    ids=bytes(pal.index(pixel) for pixel in pixels)
    return ids+b''.join(bytes(p[i] for i in (2,1,0,3)) for p in pal)+bytes(4*(256-len(pal)))


def stock_encode(stock,raw,w,h,fmt,encoder,lossless,file=None):
    args=[stock,'-hide_banner','-y','-f','rawvideo','-pixel_format',fmt,'-video_size',f'{w}x{h}','-i','pipe:0']
    if encoder: args+=['-c:v',encoder]
    if lossless is not None: args+=['-lossless',str(lossless)]
    args+=['-frames:v','1','-f','webp',file if file else 'pipe:1']
    result=run(*args,data=raw)
    selected=next(line.split(' -> webp (')[1].split(')')[0] for line in result.stderr.decode().splitlines() if ' -> webp (' in line)
    return selected,file.read_bytes() if file else result.stdout


def image_chunk(stream):
    assert stream[:4]==b'RIFF' and stream[8:12]==b'WEBP'
    at=12
    while at+8<=len(stream):
        kind=stream[at:at+4];size=struct.unpack_from('<I',stream,at+4)[0]
        if kind in (b'VP8L',b'VP8 '): return kind.decode().rstrip()
        at+=8+size+(size&1)
    raise ValueError('no image chunk')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler-revision',help='Git revision used to build the Core compiler for this run')
    p.add_argument('--cli',type=Path,required=True);p.add_argument('--reference',type=Path,required=True)
    p.add_argument('--results',type=Path)
    args=p.parse_args();cli=args.cli.resolve();stock=args.reference.resolve()/'stock-enc/ffmpeg'
    assert run(stock,'-version').stdout.startswith(b'ffmpeg version 8.1.1 ')
    named={};layout_counts={};native_edges={};status={}
    with tempfile.TemporaryDirectory(prefix='vive-webp-options-') as td:
        tmp=Path(td);path=tmp/'stock.webp';raw_path=tmp/'input.raw';ours=tmp/'vive.webp'
        square=bytes([201,77,51,0,27,53,63,255,0,255,0,128,255,0,0,255])
        for codec in (None,'webp','libwebp','libwebp_anim'):
            name=codec or 'implicit';named[name]={}
            for mode in (None,0,1):
                selected,s=stock_encode(stock,square,2,2,'rgba',codec,mode)
                fsel,file=stock_encode(stock,square,2,2,'rgba',codec,mode,path)
                assert selected==fsel==('libwebp' if codec=='libwebp' else 'libwebp_anim')
                assert image_chunk(file)==image_chunk(s)==('VP8L' if mode==1 else 'VP8')
                named[name][str(mode) if mode is not None else 'default']={'encoder':selected,'chunk':image_chunk(s)}
                if mode==1:
                    actual=run(cli,'encode-ffmpeg',2,2,'rgba','-','-',data=square).stdout
                    assert stock_rgba(stock,data=s)==stock_rgba(stock,data=file)==stock_rgba(stock,data=actual)
        for fmt in ('rgba','bgra','argb','abgr','rgb24','bgr24','gray','pal8'):
            w,h=4,3
            raw=native_bytes((square*3)[:4*w*h],fmt)
            raw_path.write_bytes(raw);run(cli,'encode-ffmpeg',w,h,fmt,raw_path,ours)
            v=run(cli,'encode-ffmpeg',w,h,fmt,'-','-',data=raw).stdout
            assert v==ours.read_bytes() and image_chunk(v)=='VP8L'
            _,stock_file=stock_encode(stock,raw,w,h,fmt,'libwebp',1,path)
            _,stock_pipe=stock_encode(stock,raw,w,h,fmt,'libwebp',1)
            expected=stock_rgba(stock,data=stock_pipe)
            assert expected==stock_rgba(stock,data=stock_file)==stock_rgba(stock,data=v),fmt
            layout_counts[fmt]=len(expected)
        w,h=71,37;raw=patterns(w,h,'gradient');hidden=0;different=0
        v=run(cli,'encode-ffmpeg',w,h,'rgba','-','-',data=raw).stdout
        actual=stock_rgba(stock,data=v)
        for codec in ('libwebp','webp'):
            _,s=stock_encode(stock,raw,w,h,'rgba',codec,1)
            ref=stock_rgba(stock,data=s);assert len(ref)==len(actual)==len(raw)
            hidden=sum(raw[i+3]==0 for i in range(0,len(raw),4))
            different=0
            for i in range(0,len(raw),4):
                if raw[i+3]:
                    assert ref[i:i+4]==actual[i:i+4]==raw[i:i+4]
                else:
                    assert actual[i:i+4]==bytes(4) and ref[i+3]==0
                    different+=actual[i:i+4]!=ref[i:i+4]
            status[codec]={'zero_alpha_pixels':hidden,'hidden_rgb_differences':different}
        assert different>0
        for w in (16383,16384):
            raw=bytes([1,2,3,255])*w
            vive=run(cli,'encode-ffmpeg',w,1,'rgba','-','-',data=raw,check=False)
            re=run(stock,'-v','error','-xerror','-f','rawvideo','-pixel_format','rgba','-video_size',f'{w}x1','-i','pipe:0',
                   '-c:v','libwebp','-lossless','1','-frames:v','1','-f','webp','pipe:1',data=raw,check=False)
            assert (vive.returncode==0)==(re.returncode==0)==(w==16383),(w,re.stderr)
            if w==16384:
                refused(vive,1,'invalid lossless WebP input or I/O failure')
            native_edges[str(w)]='accepted' if not vive.returncode else 'refused'
        for fmt,raw in [('rgba',square[:3]),('bgra',square+b'!'),('pal8',b'xx'),('xyz',square)]:
            ours.write_bytes(b'keep')
            for target in (ours,'-'):
                failure=run(cli,'encode-ffmpeg',2,2,fmt,'-',target,data=raw,check=False)
                refused(failure,1,'invalid lossless WebP input or I/O failure')
                assert not failure.stdout and ours.read_bytes()==b'keep'
    record={'ffmpeg_release':'8.1.1','ffmpeg_revision':PIN,'libwebp_release':'1.6.0','libwebp_revision':LIBWEBP,
            'core_revision':args.compiler_revision,'stock_cli_one_frame':named,
            'raw_layout_exact_rgba_bytes':layout_counts,'public_dimension_boundary':native_edges,
            'gradient_71x37':status,'invalid_raw_preserved':['short','long','short palette','unknown layout']}
    if args.results: args.results.write_text(json.dumps(record,indent=2)+'\n')
    print('12 stock codec/option pairs, 8 exact raw layouts, 2 dimension boundaries, zero-alpha gradient compared.')


if __name__=='__main__': main()
