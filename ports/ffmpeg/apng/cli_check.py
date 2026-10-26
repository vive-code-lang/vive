"""Check APNG production commands against pinned FFmpeg pixels, packet clocks and muxed packets."""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check import (FATE_FILES, Frame, assemble, chunks, compare_bytes, frames, grid, malformed,
                   png_metadata, records, run, stock_clock, stock_frames, verify_reference)
from reference import RELEASE, REVISION


APNG_FAILURE = b'invalid or unsupported APNG input, or media I/O failed'
APNG_USAGE = b'usage: vive-ffmpeg -f apng -i INPUT'
SANITIZER_DIAGNOSTICS = (b'AddressSanitizer', b'UndefinedBehaviorSanitizer',
                         b'LeakSanitizer', b'runtime error:', b'ASan runtime')


def clean_diagnostics(result):
    assert not any(marker in result.stderr for marker in SANITIZER_DIAGNOSTICS), (result.args, result.stderr)


def checked_status(result, expected, message=None):
    assert result.returncode == expected, (result.args, result.returncode, result.stderr)
    clean_diagnostics(result)
    if message is not None:
        assert message in result.stderr, (result.args, result.stderr)


def decoded_stock_frames(ffmpeg, path):
    result = stock_frames(ffmpeg, path)
    checked_status(result, 0)
    return result.stdout


def video_args(mode, fmt='rgba'):
    return [*(['-fps_mode',mode] if mode else []),'-pix_fmt',fmt,'-f','rawvideo']


def png_or_apng(ffmpeg,path):
    rec=dict(chunks(path.read_bytes()))
    if b'acTL' in rec: return decoded_stock_frames(ffmpeg,path),stock_clock(ffmpeg,path)
    raw=run(ffmpeg,'-v','error','-f','image2','-i',path,'-pix_fmt','rgba','-f','rawvideo','pipe:1').stdout
    return raw,[]


def check(cli, stock, fate, tmp):
    w,h=13,9; fs=frames()
    src=tmp/'misleading.bin'; src.write_bytes(assemble(records(w,h,fs,adam=1)))
    inputs=[src,*(fate/'fate-suite/apng'/name for name in FATE_FILES),fate/'stock/tests/data/lavf/lavf.apng']
    enc=tmp/'generated.apng';ref=tmp/'reference.apng'
    decode_results=[];mux_counts={};transcodes=[];copy_results=[]
    for path in inputs:
        width,height,count,plays,_=png_metadata(path.read_bytes()); sizes={}
        for mode in (None,'passthrough','cfr','vfr'):
            args=['-v','error','-threads','1','-i',path,*video_args(mode),'pipe:1']
            want=run(stock,*args).stdout;got=run(cli,*args).stdout
            compare_bytes(path.name+' '+str(mode),got,want)
            sizes[mode or 'default']=len(got)//(width*height*4)
        decode_results.append({'file':path.name,'input_frames':count,'output_frames':sizes})
        for limit in (None,1,2):
            args=['-v','error','-y','-i',path,'-c:v','copy',*(['-frames:v',str(limit)] if limit else []),'-f','apng']
            run(cli,*args,enc);run(stock,*args,ref)
            compare_bytes(path.name+' packet copy '+str(limit),enc.read_bytes(),ref.read_bytes())
            copy_results.append({'file':path.name,'limit':limit,'bytes':enc.stat().st_size})
        for mode in ([],['-fps_mode','passthrough'],['-enc_time_base','demux','-fps_mode','passthrough']):
            args=['-v','error','-y','-i',path,*mode,'-c:v','apng','-plays','3','-f','apng']
            run(cli,*args,enc);run(stock,*args,ref)
            ow,oc=png_or_apng(stock,enc);rw,rc=png_or_apng(stock,ref)
            compare_bytes(path.name+' transcode '+str(mode),ow,rw);assert oc==rc,(path,mode,oc,rc)
            assert png_metadata(enc.read_bytes())[3]==3
            transcodes.append({'file':path.name,'mode':mode,'frames':len(oc)})

    samples=b''.join(bytes(v for row in grid(Frame(w,h,0,0,1,1,0,0,seed),6,8) for pixel in row for v in pixel) for seed in (13,79,11,23))
    for i,rate in enumerate(('25','30000/1001','24000/1001','7/2','60000/1001','3.5')):
        args=['-v','error','-y','-f','rawvideo','-pix_fmt','rgba','-s',f'{w}x{h}','-framerate',rate,'-i','pipe:0',
              '-pred',str(i),*(['-flags','+ildct'] if i%2 else []),'-plays',str(i),'-final_delay','1/7','-f','apng']
        run(cli,*args,enc,payload=samples);run(stock,*args,ref,payload=samples)
        for out in (enc,ref):
            pix,clocks=png_or_apng(stock,out);compare_bytes('input planes '+rate,pix,samples);assert png_metadata(out.read_bytes())[3]==i
        assert stock_clock(stock,enc)==stock_clock(stock,ref)
        mux_counts[rate]=stock_clock(stock,enc)
    base=['-v','error','-f','rawvideo','-pixel_format','rgba','-video_size',f'{w}x{h}','-i','pipe:0','-f','apng']
    made=run(cli,*base,'pipe:1',payload=samples).stdout
    upstream=run(stock,*base,'pipe:1',payload=samples).stdout
    def declared(blob): return struct.unpack('>II',next(body for kind,body in chunks(blob) if kind==b'acTL'))[0]
    assert declared(made)==4 and declared(upstream)==0xffffffff
    for blob in (made,upstream):
        for prefix in ([],['-f','apng']):
            args=['-v','error',*prefix,'-i','pipe:0',*video_args('passthrough'),'pipe:1']
            actual=run(cli,*args,payload=blob);compare_bytes('recognized pipe input',actual.stdout,samples)
        enc.write_bytes(blob);compare_bytes('file form of nonseekable mux',decoded_stock_frames(stock,enc),samples)
    for limit in (0,1):
        for exe,out in ((cli,enc),(stock,ref)):
            r=run(exe,*base,'-y','-frames:v',str(limit),out,payload=samples,check=False)
            checked_status(r, 0 if limit else 234)
        if not limit: compare_bytes('zero-frame mux',enc.read_bytes(),ref.read_bytes())
        else:
            assert b'acTL' not in dict(chunks(enc.read_bytes()))
            compare_bytes('one frame becomes a static PNG',png_or_apng(stock,enc)[0],samples[:w*h*4])
            compare_bytes('ordinary single-frame mux bytes',enc.read_bytes(),ref.read_bytes())
            args=['-i',enc,*video_args(None),'pipe:1']
            compare_bytes('automatic re-open of one-frame .apng',run(cli,*args).stdout,run(stock,'-v','error',*args).stdout)
            for exe in (cli,stock):
                r=run(exe,'-v','error','-i',enc,'-c:v','copy','-f','apng','pipe:1',check=False)
                checked_status(r, 234, APNG_FAILURE if exe == cli else None)
                assert not r.stdout

    loops={}
    for plays in (0,1,2,3):
        src.write_bytes(assemble(records(w,h,fs,plays=plays)))
        want=2*len(fs)+2 if not plays else len(fs)*plays
        args=['-v','error','-f','apng','-ignore_loop','0','-nofind_stream_info','-i',src,
              '-frames:v',str(want if not plays else want+1),*video_args('passthrough'),'pipe:1']
        got=run(cli,*args).stdout; target=run(stock,*args).stdout
        compare_bytes('honor plays '+str(plays),got,target); assert len(got)==want*w*h*4
        loops[str(plays)]=want
    src.write_bytes(assemble(records(w,h,fs)))
    for name,options in [('default-fps',['-default_fps','25']),('max-fps',['-max_fps','12']),('both',['-default_fps','25','-max_fps','12']),('zero-default-fps',['-default_fps','0'])]:
        args=['-v','error','-y','-f','apng',*options,'-i',src,'-enc_time_base','demux','-fps_mode','passthrough','-f','apng']
        run(cli,*args,enc);run(stock,*args,ref)
        assert stock_clock(stock,enc)==stock_clock(stock,ref),(name,stock_clock(stock,enc),stock_clock(stock,ref))

    long_specs=[replace(f,num=(65535 if i==0 else 1),den=(1 if i==0 else 25)) for i,f in enumerate(fs[:3])]
    long_input=tmp/'long-delay.png';long_input.write_bytes(assemble(records(w,h,long_specs)))
    args=['-v','error','-y','-i',long_input,'-enc_time_base','demux','-fps_mode','passthrough','-f','apng']
    run(cli,*args,enc);run(stock,*args,ref)
    long_clock=stock_clock(stock,enc);assert long_clock==stock_clock(stock,ref),(long_clock,stock_clock(stock,ref))

    copy_only={'gray1':assemble(records(w,h,fs,color=0,depth=1)),
               'damaged-compression':malformed(fs)['last-zlib-truncated']}
    for name,data in copy_only.items():
        copy_in=tmp/(name+'.png');copy_in.write_bytes(data)
        args=['-v','error','-y','-f','apng','-i',copy_in,'-c:v','copy','-f','apng']
        run(cli,*args,enc);run(stock,*args,ref)
        compare_bytes('copy without pixel decoding '+name,enc.read_bytes(),ref.read_bytes())

    sentinel=b'preserve output until verified'
    invalid=malformed(fs)
    for label in ('last-fdat-crc','last-zlib-truncated','gap-fdat','count-plus-one','truncated-iend','invalid-hidden-poster'):
        enc.write_bytes(sentinel)
        for dest in (enc,'pipe:1'):
            r=run(cli,'-v','error','-y','-f','apng','-i','pipe:0',*video_args('passthrough'),dest,payload=invalid[label],check=False)
            checked_status(r, 1, APNG_FAILURE)
            assert not r.stdout and enc.read_bytes()==sentinel,label
    corrupted=tmp/'bad-control-CRC.bin';corrupted.write_bytes(invalid['last-fdat-crc'])
    enc.write_bytes(sentinel)
    r=run(cli,'-v','error','-y','-i',corrupted,*video_args('passthrough'),enc,check=False)
    checked_status(r, 1, APNG_FAILURE)
    assert enc.read_bytes()==sentinel
    for label,extra,data in [('no-frame',[],b''),('short-only',[],samples[:1]),('strict-short-tail',['-xerror'],samples+b'x')]:
        enc.write_bytes(sentinel)
        r=run(cli,*extra,'-y',*base,enc,payload=data,check=False)
        checked_status(r, 1, APNG_FAILURE)
        assert not r.stdout and enc.read_bytes()==sentinel,label
    run(cli,'-y',*base,enc,payload=samples+b'junk')
    compare_bytes('complete frames before a short raw tail',png_or_apng(stock,enc)[0],samples)
    for args in (['-plays','65536'],['-final_delay','1/0'],['-pred','6']):
        enc.write_bytes(sentinel)
        r=run(cli,'-y',*base,*args,enc,payload=samples,check=False)
        checked_status(r, 2, APNG_USAGE)
        assert not r.stdout and enc.read_bytes()==sentinel,args
    valid=src.read_bytes()
    r=run(cli,'-y','-f','apng','-i',src,*video_args('passthrough'),src,check=False)
    checked_status(r, 1, APNG_FAILURE)
    assert src.read_bytes()==valid
    enc.write_bytes(sentinel)
    r=run(cli,'-f','apng','-i',src,*video_args('passthrough'),enc,check=False)
    checked_status(r, 1, APNG_FAILURE)
    assert enc.read_bytes()==sentinel
    rd,wr=os.pipe();os.close(rd)
    with os.fdopen(wr,'wb') as sink:
        r=subprocess.run([str(cli),'-f','apng','-i',str(inputs[-1]),*video_args('passthrough'),'pipe:1'],stdout=sink,stderr=subprocess.PIPE,timeout=30)
    if r.returncode == -signal.SIGPIPE:
        clean_diagnostics(r)
    else:
        checked_status(r, 1, APNG_FAILURE)

    # Small independent samples guard non-APNG paths in the shared image dispatcher.
    sys.path.insert(0,str(HERE.parent/'mjpeg'))
    from jpeg_fixtures import make as jpeg_fixture
    jpeg,jpeg_pixels,_=jpeg_fixture(8,8,[(1,1)],flat=True)
    checks=[('mjpeg','gray',jpeg,jpeg_pixels),('pgm','gray',b'P5\n3 1\n255\n\x04\xff\x34',b'\x04\xff\x34'),
            ('pam','rgba',b'P7\nWIDTH 2\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\nTUPLTYPE RGB_ALPHA\nENDHDR\n'+samples[:8],samples[:8])]
    for codec,fmt,data,wanted in checks:
        r=run(cli,'-f','image2pipe','-c:v',codec,'-i','pipe:0','-pix_fmt',fmt,'-f','rawvideo','pipe:1',payload=data)
        compare_bytes('image dispatch '+codec,r.stdout,wanted)
    return dict(ffmpeg=RELEASE,revision=REVISION,decoded=decode_results,apng_to_apng=transcodes,packet_copy=copy_results,
                packet_copy_without_raster=list(copy_only),raw_input_clocks=mux_counts,loop_output_frames=loops,stock_pipe_declared_frames=declared(upstream),
                standalone_pipe_declared_frames=declared(made),demux_fps_options=['default-fps','max-fps','both','zero-default-fps'],long_delay_packet_clocks=long_clock,single_frame_png_bytes_equal=True,
                malformed_inputs=6,automatic_damaged_input_refusal=True,automatic_static_apng_reopen=True,short_input_refusals=3,invalid_options=3,overwrite_and_alias_refusals=2,
                closed_output_pipe_refused=True,static_regression_codecs=[name for name,*_ in checks])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli',type=Path,required=True);parser.add_argument('--fate-builds',type=Path,required=True)
    parser.add_argument('--results',type=Path)
    args=parser.parse_args();fate=args.fate_builds.resolve();stock=fate/'stock/ffmpeg';verify_reference(stock)
    with tempfile.TemporaryDirectory(prefix='vive-apng-cli-') as temp: result=check(args.cli.resolve(),stock,fate,Path(temp))
    if args.results: args.results.write_text(json.dumps(result,indent=2)+'\n')
    print(f"APNG CLI passed {len(result['decoded'])*4} frame-mode comparisons, {len(result['apng_to_apng'])} transcodes, "
          f"{len(result['packet_copy'])} byte-exact packet copies, {len(result['raw_input_clocks'])} raw rates, pipe and refusal cases.")


if __name__=='__main__': main()
