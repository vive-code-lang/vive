"""Whole codec, filter, player and bitstream-filter command profiles."""
from functools import partial
import json
from pathlib import Path
import struct
import subprocess
import sys
import zlib

from model import HERE, ROOT, PORT, Job

sys.path.insert(0,str(PORT/'upstream'))


def exact(expected,path):
    if path.read_bytes()!=expected:
        raise RuntimeError(f'{path.name} differs from the original input oracle')
    return len(expected)


def positive_timer(path):
    ns=int(path.read_text())
    if ns <= 0:
        raise ValueError('codec harness did not report a positive time')
    return True


def pcm(n):
    from fixtures import bench_input
    return bench_input('s16le',n)


def png(products,work):
    from png_check import SIGNATURE, chunk, scanlines
    from png_file_check import output_args
    from qoi_timing import pixels
    stock = products.exe('stock','vive-png-scanlines/stock/ffmpeg')
    registered = products.exe('registered','vive-png-scanlines/vive/ffmpeg')
    app = products.exe('checked','standalone-png-cli/release/vive-ffmpeg')
    jobs=[]
    for layout in (0,1):
        width,height=128,96
        rgba=pixels(width,height,'repeating-rgba',None)
        rows=[[rgba[i:i+4] for i in range(y*width*4,(y+1)*width*4,4)] for y in range(height)]
        data,_=scanlines(rows,6,8,layout,0)
        source=work/f'png-{layout}.png'
        header=struct.pack('>IIBBBBB',width,height,8,6,0,0,layout)
        source.write_bytes(SIGNATURE+chunk(b'IHDR',header)+chunk(b'IDAT',zlib.compress(data))+chunk(b'IEND',b''))
        arms={'stock':output_args(stock,True,source,'-'),'registered':output_args(registered,True,source,'-'),
              'checked':output_args(app,False,source,'-')}
        jobs.append(Job('adam7' if layout else 'rows',arms,partial(exact,rgba),width*height,'pixel'))
    return jobs,'The original 128×96 repeating-RGBA PNG generator, normal and Adam7 scanlines. Each arm opens the file, inflates IDAT, reconstructs every sample and writes RGBA. The independent source pixels qualify all three arms.'


def qoi_resident(products,work):
    from qoi_timing import harness
    from recipes import FIXTURES
    source = ROOT/'benchmarks/cases/ports/ffmpeg/video/video_common'
    exes = {name: products.exe(name,'vive-qoi-substitution/'+part+'/ffmpeg')
            for name,part in [('stock','stock'),('checked','vive')]}
    programs = {name:harness(exe.parent,work,name+'-resident') for name,exe in exes.items()}
    jobs=[]
    for content in ('noisy','repeating'):
        packet=source/('qoi-'+content+'.qoi')
        pixels=source/('qoi-'+content+'.rgba')
        if not pixels.exists():
            pixels=work/(content+'.rgba')
            subprocess.run([exes['stock'],'-v','error','-f','image2pipe','-c:v','qoi','-i',packet,
                            '-pix_fmt','rgba','-f','rawvideo','-y',pixels],check=True)
        width,height=struct.unpack('>II',packet.read_bytes()[4:12])
        for direction in ('encode','decode'):
            args=[direction,width,height,pixels,packet,32]
            arms={name:[exe,*args] for name,exe in programs.items()}
            jobs.append(Job(content+'-'+direction,arms,positive_timer,32,'frame',lambda p:{'operation_ns':int(p.read_text())}))
    return jobs,'Preloaded public AVCodec send/receive/release using the original QOI timing client. The client compares the generated packet or decoded pixels to the oracle before accepting the measurement. operation_ns covers 32 resident frames.'


def filters(products,work,variant):
    from ffv1.check import authored
    from recipes import raw
    if variant=='transpose':
        stock=products.exe('stock','transpose-maintained-release/stock/ffmpeg')
        checked=products.exe('checked','transpose-maintained-release/vive/ffmpeg')
        jobs=[]
        for fmt in ['yuv420p','bgra']:
            width,height,count=64,48,4
            source=work/(fmt+'.raw');source.write_bytes(b''.join(authored(fmt,width,height,count)))
            args=['-v','error','-f','rawvideo','-pixel_format',fmt,'-video_size',f'{width}x{height}',
                '-i',source,'-vf','transpose=clock','-frames:v',str(count),'-threads:v','1','-f','rawvideo','pipe:1']
            jobs.append(Job(fmt,{'stock':[stock,*args],'checked':[checked,*args]},raw,count,'frame'))
        return jobs,'Four non-square frames through the registered transpose filter, packed RGBA and planar subsampled YUV, including the demuxer and rawvideo writer.'
    stock=products.exe('stock','release-media-next/stock/ffmpeg');checked=products.exe('checked','release-media-next/vive/ffmpeg')
    n=4096;source=work/'signal.pcm';source.write_bytes(pcm(n))
    af='volume=0.5:precision=fixed' if variant=='volume' else 'aresample=44100'
    args=['-v','error','-f','s16le','-ar','48000','-ac','1','-i',source,'-af',af,
        '-c:a','pcm_s16le','-f','s16le','pipe:1']
    return [Job(variant,{'stock':[stock,*args],'checked':[checked,*args]},raw,n,'input sample')], 'Complete mono PCM filter command including format negotiation, filter state, buffered output, flush and write. Verify all returned PCM bytes.'


def lossless(products,work,codec):
    from ffv1.check import authored
    from recipes import media
    stock=products.exe('stock','release-media-next/stock/ffmpeg');checked=products.exe('checked','release-media-next/vive/ffmpeg')
    if codec=='ffv1':
        width,height,count=64,48,4
        source=work/'input.yuv';original=b''.join(authored('yuv420p',width,height,count));source.write_bytes(original)
        encode=['-f','rawvideo','-pixel_format','yuv420p','-video_size',f'{width}x{height}','-i',source,
                '-frames:v',str(count),'-c:v','ffv1','-threads:v','1','-level','3','-g','1','-slicecrc','1','-f','matroska','pipe:1']
        decode=['-map','0:v','-pix_fmt','yuv420p','-threads:v','1','-f','rawvideo','pipe:1']
        unit='frame'
    else:
        count=8192;source=work/'input.pcm';original=pcm(count);source.write_bytes(original)
        encode=['-f','s16le','-ar','48000','-ac','1','-i',source,'-c:a','flac','-compression_level','5','-f','flac','pipe:1']
        decode=['-map','0:a','-c:a','pcm_s16le','-f','s16le','pipe:1']
        unit='sample'
    compressed=work/(codec+'.encoded')
    with compressed.open('wb') as out: subprocess.run([stock,'-v','error',*encode],stdout=out,check=True)
    enc={name:[exe,'-v','error',*encode] for name,exe in [('stock',stock),('checked',checked)]}
    dec={name:[exe,'-v','error','-threads','1','-i',compressed,*decode] for name,exe in [('stock',stock),('checked',checked)]}
    return [Job('encode',enc,partial(media,stock,frames=count if codec=='ffv1' else None,parse_stream=codec=='flac'),count,unit),Job('decode',dec,partial(exact,original),count,unit)], 'Paired registered encoder and decoder, complete file/pipe commands. Qualify packet bytes/timing and decoded source samples or planar pixels.'


def bsf(products,work,mode):
    from recipes import FIXTURES,raw
    stock=products.exe('stock','packet-bsf/qualified/stock/ffmpeg');checked=products.exe('checked','packet-bsf/qualified/vive/ffmpeg')
    if mode=='chomp':
        source=work/'padded.pcm';source.write_bytes(pcm(600)+bytes(600))
        args=['-f','s16le','-ar','8000','-ac','1','-i',source,'-map','0:a','-c:a','copy','-bsf:a','chomp','-f','data','pipe:1']
        unit='input byte';count=source.stat().st_size
    else:
        # WAVEFORMATEX carries real codec extradata in front of a PCM AVPacket.
        source=work/'extradata.wav'
        payload=pcm(512);extra=b'VIVEBSF!'
        fmt=struct.pack('<HHIIHHH',1,1,8000,16000,2,16,len(extra))+extra
        body=b'WAVEfmt '+struct.pack('<I',len(fmt))+fmt+b'data'+struct.pack('<I',len(payload))+payload
        source.write_bytes(b'RIFF'+struct.pack('<I',len(body))+body)
        args=['-f','wav','-i',source,'-map','0:a','-c:a','copy','-bsf:a','dump_extra=freq=all','-f','data','pipe:1']
        unit='packet';count=1
    return [Job(mode,{n:[exe,'-v','error',*args] for n,exe in [('stock',stock),('checked',checked)]},partial(exact,pcm(600) if mode=='chomp' else extra+payload),count,unit)], 'Run the registered bitstream filter over real FFmpeg AVPackets, keep stream-copy output observable, and compare the filtered bytes from both full commands.'


def play(products,work):
    from play.check import shim_env
    base=products.cache/'ffplay-workload'
    stock=products.exe('stock','ffplay-workload/stock/ffplay');checked=products.exe('checked','ffplay-workload/pipe-release/vive-ffplay')
    gate=json.loads((base/'selected.json').read_text())
    assert any(r['name']=='rational-rate' and r['exact_display_RGBA_bytes'] for r in gate['video'])
    env=shim_env(base/'sdl')
    envopts=[k+'='+v for k,v in env.items() if k.startswith(('SDL_','DYLD_LIBRARY_PATH','LD_LIBRARY_PATH'))]
    # The original qualification interposed an SDL renderer and audio callback. Its release clock uses the dummy backends without interposition.
    specs=[('audio','inclusive-packet-file.wav',['-nodisp','-t','64ms','-f','wav'],1024,'sample'),
           ('audio-512ms','pcm16-8000-1-file.wav',['-nodisp','-f','wav'],4096,'sample'),
           ('video','rational-rate.y4m',['-an','-f','yuv4mpegpipe'],8,'frame')]
    jobs=[]
    for name,file,options,count,unit in specs:
        path=base/'selected-tests'/file
        opts=['-hide_banner','-autoexit','-nostats','-v','error',*options,path]
        jobs.append(Job(name,{n:['env',*envopts,exe,*opts] for n,exe in [('stock',stock),('checked',checked)]},
            lambda p:p.read_bytes(),count,unit))
    return jobs,'The original headless player release cohorts. The saved qualification contains renderer readback and audio callback evidence. The timed release processes use SDL dummy audio/video, include the clock delay, and exit at the end of playback.'


def packet_audio(products,work,variant):
    from recipes import raw
    if variant=='mp3':
        stock=products.exe('stock','mpaudio-registered/layer3/stock/ffmpeg')
        checked=products.exe('checked','mpaudio-registered/layer3/vive/ffmpeg')
        jobs=[]
        for sample in ('mp3-conformance/compl.bit','mp3-conformance/he_44khz.bit','minimp3/l3-test45.bit'):
            src=products.inputs.get(Path(sample).stem,products.cache/'mpaudio-registered/samples'/sample)
            args=['-v','error','-threads','1','-c:a','mp3float','-f','mp3','-i',src,
                  '-frames:a','8','-c:a','pcm_f32le','-f','f32le','pipe:1']
            jobs.append(Job(src.stem,{n:[exe,*args] for n,exe in [('stock',stock),('checked',checked)]},raw,8,'audio frame'))
        return jobs,'First eight frames of three original MPEG layer III conformance inputs through the registered float decoder. Compare complete interleaved f32 PCM; process cost includes opening the conformance stream and writing the samples.'
    stock=products.exe('stock','full-media-builtin-release/stock/ffmpeg')
    checked=products.exe('checked','full-media-builtin-release/vive/ffmpeg')
    jobs=[]
    for n in (160,4096):
        source=work/f'{n}.s16';expected=pcm(n);source.write_bytes(expected)
        codec='pcm_s24be' if variant=='pcm24' else 'adpcm_ima_wav'
        container='s24be' if variant=='pcm24' else 'wav'
        args=['-v','error','-f','s16le','-ar','8000','-ac','1','-i',source,'-c:a',codec,'-f',container,'pipe:1']
        compressed=work/f'{n}.{container}'
        with compressed.open('wb') as out: subprocess.run([stock,*args],stdout=out,check=True)
        decode=['-v','error','-f',container,*(['-ar','8000','-ac','1'] if container=='s24be' else []),
                '-i',compressed,'-c:a','pcm_s16le','-f','s16le','pipe:1']
        enc={arm:[exe,*args] for arm,exe in [('stock',stock),('checked',checked)]}
        dec={arm:[exe,*decode] for arm,exe in [('stock',stock),('checked',checked)]}
        jobs.extend([Job(f'encode-{n}',enc,raw,n,'input sample'),Job(f'decode-{n}',dec,raw,n,'source sample')])
    return jobs,'Real registered encode and decode processes at a short packet and a larger block. The PCM and IMA control paths produce observable compressed data and decoded samples.'


def webp(products,work):
    from recipes import raw
    stock=products.exe('stock','webp-lossless/reference/stock/ffmpeg')
    checked=products.exe('checked','webp-lossless/app-final/vive-ffmpeg')
    jobs=[]
    for name in ('rgb_lossless','dual_transform','rgba_lossless'):
        source=products.inputs.get(name,products.cache/'webp-lossless/reference/fate-suite/webp'/(name+'.webp'))
        args=['-f','webp_pipe','-i',source,'-pix_fmt','rgba','-f','rawvideo','pipe:1']
        jobs.append(Job(name,{'stock':[stock,'-v','error',*args],'checked':[checked,*args]},raw,1,'image'))
    return jobs,'The original FATE RGB, alpha and dual-transform lossless WebP images decoded to complete RGBA through the checked standalone command and pinned stock FFmpeg.'


def transcode(products,work):
    from authoring.transcode.bench import emit_rgb,emit_yuv,video_args
    from recipes import raw
    receipts=json.loads((PORT/'results/transcode/bench.json').read_text())['binaries']
    exes={label:products.exe(label,Path(receipts[name]['path']).relative_to('.research-cache/ffmpeg'))
          for label,name in [('stock','stock'),('checked','vive'),('control','c')]}
    jobs=[]
    for name,fmt,w,h,count,extension in [('qtrle-key','rgb24',32,24,1,'mov'),('qtrle-delta','rgb24',64,48,8,'mov'),
                                        ('mpeg4-reordered','yuv420p',64,48,9,'mp4')]:
        src=work/(name+'.raw');movie=work/(name+'.'+extension)
        with src.open('wb') as out:
            (emit_rgb if fmt=='rgb24' else emit_yuv)(out,w,h,count)
        options=['-c:v','qtrle','-g','12'] if fmt=='rgb24' else ['-c:v','mpeg4','-bf','2','-g','12','-q:v','3']
        subprocess.run([exes['stock'],'-v','error','-f','rawvideo','-pixel_format',fmt,
             '-video_size',f'{w}x{h}','-framerate','24','-i',src,'-an',*options,'-threads:v','1','-y',movie],check=True)
        commands={label:video_args(exe,arm,movie,fmt,'pipe:1' if label=='stock' else '-')
                  for (label,exe),arm in zip(exes.items(),('stock','vive','c'))}
        jobs.append(Job(name,commands,partial(exact,src.read_bytes()) if fmt=='rgb24' else raw,count,'frame'))
    return jobs,'Complete file-to-raw decode in the original checked, independent C and stock executables. One QTRLE key picture, eight stateful QTRLE pictures, and nine reordered MPEG-4 pictures retain the original pattern generators and decoder drain.'


def aiff(products,work):
    from aiff.check import command
    from recipes import raw
    stock=products.exe('stock','vive-media-reverse-builtin/stock/ffmpeg')
    checked=products.exe('checked','aiff-port/pinned/vive-aiff')
    size=16*1024
    # The original 4,096-byte cycle includes all byte values and four-byte stereo frames.
    pattern=bytes((i*157+i//2*11+95)&255 for i in range(4096))
    data=(pattern*(size//len(pattern)))
    src=work/'stereo.s16be'
    src.write_bytes(data)
    exes={'stock':stock,'checked':checked}
    files={name:work/(name+'.aiff') for name in exes}
    mux={name:command(exe,src,files[name],'s16be','aiff',rate=48000,channels=2) for name,exe in exes.items()}
    subprocess.run(mux['stock'],stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,check=True)
    demux={name:command(exe,files['stock'],'pipe:1','aiff','s16be') for name,exe in exes.items()}
    return [Job('seekable-mux',mux,raw,size,'PCM byte',output_files=files),
            Job('file-to-pipe-demux',demux,partial(exact,data),size,'PCM byte')], 'The original shortest 16 KiB stereo signed big-endian PCM cohort. Mux opens and rewrites a seekable AIFF header. Demux reads the file and emits all samples through a pipe. Compare full containers and original PCM before timing each complete command.'


def probe(products,work):
    from aiff.check import command
    from recipes import raw
    stock=products.exe('stock','vive-media-reverse-builtin/stock/ffprobe')
    checked=products.exe('checked','native-ffprobe.NpwWRWG8/aiff-release/vive-ffprobe')
    exes={'stock':stock,'checked':checked}
    rawfile=work/'stereo.s16le'
    rawfile.write_bytes(bytes(range(256))*256)
    def records(path):
        result=json.loads(path.read_bytes())
        if not result.get('packets'):
            raise ValueError(f'{path.name} has no observed packets')
        return result
    jobs=[]
    media=stock.with_name('ffmpeg')
    for fmt,codec in [('wav','pcm_s16le'),('aiff','pcm_s16be')]:
        src=work/('stereo.'+fmt)
        subprocess.run([media,'-v','error','-y','-f','s16le','-ar','44100','-ac','2','-i',rawfile,
                        '-c:a',codec,'-f',fmt,src],check=True)
        options=['-v','error','-show_format','-show_streams','-show_packets','-of','json',src]
        jobs.append(Job(fmt+'-format-stream-packets',{name:[exe,*options] for name,exe in exes.items()},
                        records,src.stat().st_size,'input byte'))
    return jobs,'Complete WAVE and AIFF FFprobe JSON commands on identical 64 KiB stereo samples. Observe format detection, stream and packet enumeration, and rendering. Compare every returned format, stream and packet field.'


def probe_scalar(products,work):
    from recipes import raw
    exes={'stock':products.exe('stock','historical/probe-stock/ffprobe'),
          'before':products.exe('before','historical/probe-before/vive-ffprobe'),
          'checked':products.exe('checked','historical/probe-after/vive-ffprobe')}
    source=work/'stereo.s16le'
    source.write_bytes(bytes(range(256))*256)
    args=['-v','error','-f','s16le','-sample_rate','44100','-ch_layout','stereo',
          '-show_packets','-show_entries','packet=pos,size,pts,dts,duration','-of','csv=p=0',source]
    return [Job('64k-packet-projection',{name:[exe,*args] for name,exe in exes.items()},raw,65536,'input byte')], 'The original short scalar-call whole-process probe: 64 KiB of stereo raw PCM and the original five-column CSV packet projection. Compare stock with the historical before and after probe source built by one Core exporter.'


def ffmpeg_timer(log):
    """FFmpeg's internal transcode clocks, separate from process startup."""
    import re
    user, system, real = map(float, re.search(
        rb'bench: utime=([\d.]+)s stime=([\d.]+)s rtime=([\d.]+)s', log).groups())
    return {'operation_ns': round(real*1e9), 'operation_cpu_ns': round((user+system)*1e9)}


def v360_mpeg4(products, work):
    from recipes import STOCK, CHECKED, raw
    stock = products.exe('stock', STOCK)
    programs = {'stock': stock, 'checked': products.exe('checked', CHECKED)}
    if 'before' in products.overrides:
        programs['before'] = products.exe('before', products.overrides['before'])
    source = products.inputs.get('crew', products.cache/'fate/samples/h264/crew_cif.nal')
    yuv = work/'crew.yuv'
    subprocess.run([stock, '-v', 'fatal', '-threads', '1', '-i', source, '-an',
                    '-vf', 'scale=352:288', '-pix_fmt', 'yuv420p', '-threads:v', '1',
                    '-f', 'rawvideo', yuv], check=True)
    count = yuv.stat().st_size // (352*288*3//2)
    jobs = []
    for name, cpu in [('native', []), ('portable', ['-cpuflags', '0'])]:
        args = ['-nostdin', '-nostats', '-benchmark', *cpu, '-filter_threads', '1',
                '-threads', '1', '-f', 'rawvideo', '-video_size', '352x288',
                '-pixel_format', 'yuv420p', '-framerate', '25', '-i', yuv,
                '-vf', 'v360=e:flat:interp=linear:yaw=11:pitch=-7:w=320:h=240',
                '-an', '-threads:v', '1', '-c:v', 'mpeg4', '-g', '12', '-bf', '2',
                '-q:v', '3', '-f', 'm4v', 'pipe:1']
        arms = {arm: [exe, *args] for arm, exe in programs.items()}
        jobs.append(Job(name, arms, raw, count, 'frame', stderr_timer=ffmpeg_timer))
    return jobs, (
        f'Stock decodes {source.name} to {count} YUV420P frames before timing. '
        'Compare every MPEG-4 stream byte with stock separately under each CPU selection. '
        'FFmpeg -benchmark measures the internal transcode including graph setup, raw frame input, '
        'V360 projection, MPEG-4 encoding with B pictures, output and flush. '
        'The outer clocks include process startup and exit. Portable disables FFmpeg CPU dispatch.'
    )
