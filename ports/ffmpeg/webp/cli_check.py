"""Exercise the registered lossless WebP command against FFmpeg's actual files, pipes and options."""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import FATE, PIN, refused, run, stock_rgba
from decode_fixtures import malformed
from decode_check import patterns
from option_check import image_chunk, native_bytes
from prepare_encoder import LIBWEBP


def invoke(exe,args,data=None,check=True):
    return run(exe,'-v','error',*args,data=data,check=check)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler-revision',help='Git revision used to build the Core compiler for this run')
    parser.add_argument('--app',required=True,type=Path);parser.add_argument('--reference',required=True,type=Path)
    parser.add_argument('--results',type=Path)
    args=parser.parse_args();app=args.app.resolve();root=args.reference.resolve();stock=root/'stock-enc/ffmpeg'
    assert run(stock,'-version').stdout.startswith(b'ffmpeg version 8.1.1 ')
    modes=[];encodes=[];series=[];negative=[];scales=[];regressions=[];semantics={}
    with tempfile.TemporaryDirectory(prefix='vive-webp-ffmpeg-') as tmp:
        temp=Path(tmp);file=temp/'src.webp';rawfile=temp/'input.raw';packet=temp/'output.webp';output=temp/'video.raw'
        for name in FATE:
            data=(root/'fate-suite/webp'/name).read_bytes();file.write_bytes(data)
            for source in ('automatic-file','automatic-pipe','webp_pipe','image2pipe','image2'):
                if source.startswith('automatic'): inp=['-i',file if source.endswith('file') else 'pipe:0']
                else: inp=['-f',source,'-c:v','webp','-i',file if source=='image2' else 'pipe:0']
                for fmt in ((None,'rgba','bgra','argb','abgr','rgb24','bgr24','gray') if source=='webp_pipe' else (None,'rgba')):
                    options=inp+(['-pix_fmt',fmt] if fmt else [])+['-f','rawvideo']
                    ref=invoke(stock,options+['pipe:1'],data).stdout
                    v=invoke(app,options+['pipe:1'],data).stdout
                    invoke(app,['-y',*options,output],data)
                    assert ref and v==ref==output.read_bytes(),(name,source,fmt)
                    modes.append({'source':source,'format':fmt or 'default-argb','asset':name,'raw_bytes':len(v)})
        sample=(root/'fate-suite/webp/rgb_lossless.webp').read_bytes()
        d=sample*3
        for frame_limit in (None,0,1,2,3,4):
            cap=['-frames:v',str(frame_limit)] if frame_limit is not None else []
            cmd=['-f','webp_pipe','-i','pipe:0',*cap,'-pix_fmt','rgba','-f','rawvideo','pipe:1']
            r=invoke(stock,cmd,d).stdout;v=invoke(app,cmd,d).stdout
            assert v==r,(frame_limit,len(v),len(r));series.append({'limit':frame_limit,'bytes':len(v)})
        for shape,method in (('27x22','neighbor'),('6x6','bilinear'),('14x10','bicubic')):
            for fmt in (None,'rgba','bgra'):
                cmd=['-f','webp_pipe','-i','pipe:0','-s',shape,'-sws_flags',method,*(['-pix_fmt',fmt] if fmt else []),'-f','rawvideo','pipe:1']
                v=invoke(app,cmd,sample).stdout;r=invoke(stock,cmd,sample).stdout
                assert v==r,(shape,method,fmt);scales.append({'shape':shape,'filter':method,'format':fmt or 'default-argb'})
        pixel=bytes((201,77,51,0,27,53,63,255,0,255,0,128,255,0,0,255))*3
        for fmt in ('rgba','bgra','argb','abgr','rgb24','bgr24','gray','pal8'):
            raw=native_bytes(pixel,fmt);rawfile.write_bytes(raw)
            for code,container in (('libwebp','webp'),('webp','webp'),('libwebp_anim','webp'),(None,'webp'),('libwebp','image2pipe'),(None,None),(None,'image2')):
                enc=['-c:v',code] if code else []
                mux=['-f',container] if container else []
                options=['-f','rawvideo','-pixel_format',fmt,'-video_size','4x3','-i',rawfile,*enc,'-lossless','1']
                actual=invoke(app,['-y',*options,*mux,packet]);v=packet.read_bytes()
                expected=invoke(stock,['-y',*options,*mux,packet]);r=packet.read_bytes()
                assert image_chunk(v)==image_chunk(r)=='VP8L'
                assert stock_rgba(stock,data=v)==stock_rgba(stock,data=r),(fmt,code,container)
                if container in ('webp','image2pipe'):
                    options[options.index(rawfile)]='pipe:0'
                    vp=invoke(app,[*options,*mux,'pipe:1'],raw).stdout;rp=invoke(stock,[*options,*mux,'pipe:1'],raw).stdout
                    assert vp==v and stock_rgba(stock,data=vp)==stock_rgba(stock,data=rp),(fmt,code,container)
                encodes.append({'raw':fmt,'encoder':code or 'implicit','mux':container or 'extension'})
        rawfile.write_bytes(pixel)
        base=['-f','rawvideo','-pixel_format','rgba','-video_size','4x3','-i','pipe:0','-c:v','libwebp']
        for outfmt in ('bgra','rgba','argb','abgr','rgb24','bgr24','gray','pal8'):
            cmd=[*base,'-pix_fmt',outfmt,'-lossless','1','-f','webp','pipe:1']
            v=invoke(app,cmd,pixel).stdout;r=invoke(stock,cmd,pixel).stdout
            assert stock_rgba(stock,data=v)==stock_rgba(stock,data=r),outfmt
        gradient=patterns(71,37,'gradient')
        cmd=['-f','rawvideo','-pixel_format','rgba','-video_size','71x37','-i','pipe:0','-c:v','libwebp','-lossless','1','-f','webp','pipe:1']
        ours=stock_rgba(stock,data=invoke(app,cmd,gradient).stdout);other=stock_rgba(stock,data=invoke(stock,cmd,gradient).stdout)
        visible=hidden=diff=0
        for i in range(0,len(gradient),4):
            if gradient[i+3]:
                assert ours[i:i+4]==other[i:i+4]==gradient[i:i+4];visible+=1
            else:
                assert ours[i:i+4]==bytes(4) and other[i+3]==0
                hidden+=1;diff+=ours[i:i+4]!=other[i:i+4]
        semantics['gradient']={'visible_exact':visible,'zero_alpha':hidden,'hidden_rgb_differences':diff}
        for cap in (0,1):
            cmd=[*base,'-lossless','1','-frames:v',str(cap),'-f','webp','pipe:1']
            v=invoke(app,cmd,pixel*2).stdout;r=invoke(stock,cmd,pixel*2).stdout
            assert (not v and not r) if cap==0 else stock_rgba(stock,data=v)==stock_rgba(stock,data=r)
        for codec in ('libwebp','webp','libwebp_anim',None):
            for val in (None,0):
                c=['-c:v',codec] if codec else []
                cmd=[*base[:-2],*c,*(['-lossless',str(val)] if val is not None else []),'-f','webp','pipe:1']
                r=invoke(stock,cmd,pixel).stdout;v=invoke(app,cmd,pixel,False)
                assert image_chunk(r)=='VP8'
                refused(v,1,'lossy WebP encoding is not supported');assert not v.stdout
                negative.append(f'default-{codec}-{val}')
        for fmt in ('webp','image2pipe'):
            cmd=[*base,'-lossless','1','-f',fmt,'pipe:1']
            r=invoke(stock,cmd,pixel*2).stdout;v=invoke(app,cmd,pixel*2,False)
            assert (b'ANIM' in r) if fmt=='webp' else r.count(b'RIFF')==2
            refused(v,1,'multi-frame WebP encoding is not supported');assert not v.stdout
            negative.append('multi-output-'+fmt)
        for name,bad in [('truncated',sample[:-5]),*list(malformed())[:8]]:
            for stream in (bad,sample+bad):
                output.write_bytes(b'keep')
                cmd=['-y','-xerror','-f','webp_pipe','-i','pipe:0','-pix_fmt','rgba','-f','rawvideo']
                named=invoke(app,[*cmd,output],stream,False);pipe=invoke(app,[*cmd,'pipe:1'],stream,False)
                for failure in (named,pipe):
                    refused(failure,1,'invalid or unsupported image');assert not failure.stdout
                assert output.read_bytes()==b'keep',name
            negative.append(name)
        # Preserve other dispatched still image formats through the same binary.
        for codec in ('qoi','png','pam','ppm'):
            from_format='rgb24' if codec=='ppm' else 'rgba'
            inp=native_bytes(pixel,from_format)
            encoded=invoke(app,['-f','rawvideo','-pixel_format',from_format,'-video_size','4x3','-i','pipe:0',
                               '-c:v',codec,'-f','image2pipe','pipe:1'],inp).stdout
            out=invoke(app,['-f','image2pipe','-c:v',codec,'-i','pipe:0','-pix_fmt',from_format,'-f','rawvideo','pipe:1'],encoded).stdout
            assert out==inp,codec;regressions.append(codec)
        file.write_bytes(sample);alias=temp/'same.webp';alias.hardlink_to(file)
        refused(invoke(app,['-y','-i',file,'-f','rawvideo',alias],check=False),1,'invalid or unsupported image')
        assert file.read_bytes()==sample
        readfd,writefd=os.pipe();os.close(readfd)
        with os.fdopen(writefd,'wb') as unavailable:
            command=[str(app),'-f','webp_pipe','-i',str(file),'-f','rawvideo','pipe:1']
            closed=subprocess.run(command,stdout=unavailable,stderr=subprocess.PIPE)
        if closed.returncode == -signal.SIGPIPE:
            refused(closed,-signal.SIGPIPE,'')
        else:
            refused(closed,1,'invalid or unsupported image')
        negative+=['source-output-alias','closed-output-pipe']
    result={'ffmpeg_revision':PIN,'libwebp_revision':LIBWEBP,'core_revision':args.compiler_revision,
            'registered_decode_comparisons':len(modes),'decode_rgba_or_native_bytes_total':sum(a['raw_bytes'] for a in modes),
            'fate_assets':FATE,'decode_input_modes':sorted({r['source'] for r in modes}),'decode_raw_formats':sorted({r['format'] for r in modes}),
            'registered_encoded_layout_codec_mux_comparisons':len(encodes),'encoder_input_layouts':sorted({r['raw'] for r in encodes}),
            'explicit_output_format_negotiations':8,'concatenated_riff':series,'resized_comparisons':scales,'transparent_rgb':semantics,
            'refusals':negative,'other_image_roundtrips':regressions}
    if args.results: args.results.write_text(json.dumps(result,indent=2)+'\n')
    print(f'{len(modes)} file/pipe decodes, {len(encodes)} encode combinations, {len(scales)} scales; {len(negative)} refusals and {len(regressions)} adjacent roundtrips.')


if __name__=='__main__': main()
