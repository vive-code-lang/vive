"""Real registered FFmpeg products for historical container and decoder studies."""
from functools import partial
import importlib.util
from pathlib import Path
import struct
import subprocess
import sys

from model import HERE, Job


def module(products,case,relative):
    source=products.sources/case/'ports/ffmpeg'
    path=source/relative
    if not path.is_file():
        raise FileNotFoundError(f'{path}; stage the {case} snapshot using prepare.py')
    sys.path[:0]=[str(path.parent),str(source),str(source/'upstream')]
    name=case.replace('-','_')+'_'+path.stem
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod


def pair(products,case):
    suffix='/bin/ffmpeg' if case.startswith('ogg-') else '/ffmpeg'
    return {name:products.exe(name,'historical/'+case+'/'+side+suffix) for name,side in [('stock','stock'),('checked','vive')]}


def sample(products,key,relative):
    return products.inputs.get(key,products.cache/'historical/samples'/relative)


def daud(products,work):
    from registered import exact
    exes=pair(products,'daud')
    source=sample(products,'daud','d-cinema/THX_Science_FLT_1920-partial.302')
    data=source.read_bytes()
    count=int.from_bytes(data[:2],'big')+4
    if count!=36004: raise ValueError(f'{source} has a {count}-byte first packet; expected 36,004')
    original=data[:count]*2
    tape=work/'two-packets.302';tape.write_bytes(original)
    args=['-nostdin','-v','error','-f','daud','-i',tape,'-map','0:a','-c:a','copy','-f','daud']
    commands={name:[exe,*args,'-y','/dev/null'] for name,exe in exes.items()}
    qualify={name:[exe,*args,'pipe:1'] for name,exe in exes.items()}
    return [Job('smpte-302',commands,partial(exact,original),2,'packet',qualification=qualify)], 'Original two-packet D-Cinema command. Compare the complete 72,008-byte remux before measuring the original null-destination stock and registered processes.'


def rawvideo(products,work):
    from registered import exact
    exes=pair(products,'rawvideo')
    old=module(products,'rawvideo','rawvideo/bench.py')
    jobs=[]
    for padded in (False,True):
        src,frame,strides=old.make_input(work,320,180,4,padded)
        args=['-nostdin','-v','error','-threads','1',*old.raw_options('yuv420p','320x180',strides),
              '-i',src,'-map','0:v','-c:v','copy']
        qualify={name:[exe,*args,'-f','rawvideo','pipe:1'] for name,exe in exes.items()}
        commands={name:[exe,*args,'-f','null','-'] for name,exe in exes.items()}
        jobs.append(Job('padded' if padded else 'tight',commands,partial(exact,frame*4),4,'frame',qualification=qualify))
    return jobs,'Four original 320×180 tight or padded YUV420P frames with real demux, stream copy and null mux; qualify complete stripped frames using the original input generator.'


def caf(products,work):
    old=module(products,'caf','caf/bench.py')
    exes=pair(products,'caf')
    clients={}
    for name,exe in exes.items():
        client=work/(name+'-caf-index')
        old.client(exe.parent,client);clients[name]=client
    src=products.inputs.get('caf',HERE/'fixtures/alac-128.caf')
    def result(path):
        row=list(map(int,path.read_text().split()))
        return row[2:]
    jobs=[]
    for mode,n in [('open',8),('seek',64),('mux',8)]:
        jobs.append(Job(mode,{name:[exe,mode,src,n] for name,exe in clients.items()},result,n,'API operation',
                        lambda p:dict(zip(('operation_ns','operation_cpu_ns'),map(int,p.read_text().split()[:2])))))
    return jobs,'Original stock-generated 4,068-byte CAF with 128 ALAC packets. Rebuild and run the public AVFormat open/close, random seek/read and memory-backed mux client, comparing counts and checksums before timing.'


def ogg(products,work,case):
    from recipes import raw
    sub='ogg/vorbis/benchmark.py'
    # Both studies used the same original public AVFormat packet drain.
    if not (products.sources/case/'ports/ffmpeg'/sub).is_file():
        sub='ogg/flac_registered/benchmark.py'
    old=module(products,case,sub)
    build_client=old.client if hasattr(old,'client') else old.bench.client
    exes=pair(products,case)
    clients={name:build_client(exe.parent,name+'-drain',work) for name,exe in exes.items()}
    if case=='ogg-flac':
        files=[('chained-meta',sample(products,'ogg-flac','ogg-flac/chained-meta.ogg'))]
    else:
        if 'vorbis-first' in products.inputs:
            first=products.inputs['vorbis-first']
        else:
            generated=work/'vorbis-media'
            generated.mkdir()
            module(products,case,'ogg/vorbis/check.py').synthetic(exes['stock'].parent,generated)
            first=generated/'mux-first.ogg'
        files=[('mux-first',first),('rc2',sample(products,'ogg-vorbis','vorbis/rc2-test2_small.ogg'))]
    jobs=[]
    for label,src in files:
        qualify={name:[exe,'dump',src] for name,exe in clients.items()}
        commands={name:[exe,'bench',src,2] for name,exe in clients.items()}
        def clocks(path):
            packets,byte_count,cpu,wall=map(int,path.read_text().split())
            return dict(packets=packets,packet_bytes=byte_count,operation_cpu_ns=cpu,operation_ns=wall)
        jobs.append(Job(label,commands,raw,2,'drain',clocks,qualify))
    return jobs,'Use the original libavformat client to dump all packet bytes, stream information and side data from the FATE input. Its native monotonic and CPU clocks cover two full open/read/close drains.'


def packed_bsf(products,work):
    from recipes import raw
    exes=pair(products,'mpeg4-unpack')
    src=sample(products,'mpeg4-unpack','video/mpeg4/packed_bframes.avi')
    args=['-nostdin','-v','error','-threads','1','-f','avi','-i',src,'-map','0:v','-c:v','copy',
          '-bsf:v','mpeg4_unpack_bframes']
    commands={name:[exe,*args,'-f','m4v','-y','/dev/null'] for name,exe in exes.items()}
    qualify={name:[exe,*args,'-f','framecrc','pipe:1'] for name,exe in exes.items()}
    return [Job('packed-avi',commands,raw,15,'input packet',qualification=qualify)], 'Complete registered MPEG-4 packed-B-frame filter on the original 62,476-byte AVI. Compare per-packet frame CRCs, sizes and timing before a stream-copy M4V write to the null device.'


def cyuv(products,work):
    from recipes import sized
    exes=pair(products,'cyuv')
    cases=module(products,'cyuv','cyuv/pixels.py')
    jobs=[]
    for codec,(rel,width,height,_) in cases.FILMS.items():
        src=sample(products,codec,rel)
        args=['-v','error','-threads','1','-f','avi','-i',src,'-map','0:v','-frames:v','8',
              '-pix_fmt','yuv411p','-threads:v','1','-f','rawvideo','pipe:1']
        jobs.append(Job(codec,{name:[exe,*args] for name,exe in exes.items()},partial(sized,width*height*3//2*8),8,'frame'))
    return jobs,'First eight pictures of the original CYUV and Aura AVI files. Observe every decoded Y, U and V sample through the public registered decode command.'


def vp8(products,work):
    old=module(products,'vp8','vp8/decoder_bench.py')
    checked=products.exe('checked','historical/vp8/vive/ffmpeg')
    exe=old.build_benchmark(checked.parent,work,'clang')
    jobs=[]
    for name in ('vp80-00-comprehensive-002','vp80-03-segmentation-1408'):
        src=sample(products,name,'video/vp8/'+name+'.ivf')
        commands={arm:[exe,src,1,1,decoder] for arm,decoder in [('stock','vp8'),('checked','vp8_vive')]}
        def observation(path):
            return path.read_text().splitlines()[0]
        def clocks(path):
            row=path.read_text().splitlines()[-1].split()
            return dict(frames=int(row[-3]),operation_ns=int(row[-2]),operation_cpu_ns=int(row[-1]))
        jobs.append(Job(name,commands,observation,1,'full clip',clocks))
    return jobs,'Original 176×144 and 352×288 VP8 WebM conformance clips. The original AVCodec benchmark preloads IVF packets and measures one full single-thread decoder pass, including drain and flush. Compare packet count, frame count and decoded Adler-32.'


def fieldorder(products,work):
    from recipes import sized
    exes=pair(products,'fieldorder')
    width,height,count=352,288,2
    row=bytes((3+7*x)&255 for x in range(width))
    source=work/'two.gray'
    source.write_bytes(b''.join(bytes((v+19*y)&255 for v in row) for y in range(height))*count)
    jobs=[]
    for top,graph in [('up','copy,setfield=bff,fieldorder=tff'),('down','copy,setfield=tff,fieldorder=bff')]:
        args=['-v','error','-f','rawvideo','-pixel_format','gray','-video_size',f'{width}x{height}',
              '-i',source,'-filter_threads','1','-vf',graph,'-threads','1','-c:v','rawvideo','-f','rawvideo',
              '-frames:v',str(count),'pipe:1']
        jobs.append(Job(top,{name:[exe,*args] for name,exe in exes.items()},partial(sized,width*height*count),count,'frame'))
    return jobs,'Two 352×288 images per field-order direction in complete rawvideo filter commands. Preserve interlaced field metadata and compare full output frames.'


ARCHIVED={'daud':daud,'caf':caf,'rawvideo':rawvideo,'mpeg4-unpack':packed_bsf,'cyuv':cyuv,'vp8':vp8,
          'fieldorder':fieldorder,**{key:partial(ogg,case=key) for key in ('ogg-flac','ogg-vorbis')}}


def vflip(products,work):
    from registered import exact
    old=module(products,'vflip','vflip/bench.py')
    exes=pair(products,'vflip')
    jobs=[]
    width,height,count=352,288,2
    for fmt,graph in [('gray','vflip'),('gray','copy,vflip'),('bayer_rggb16le','vflip')]:
        bayer=fmt.startswith('bayer_')
        planes=old.pixels(fmt,[(width*(2 if bayer else 1),height)],0)
        expected=old.flipped(planes,bayer)*count
        src=work/(fmt+'.raw')
        src.write_bytes(old.pack(planes))
        args=['-v','error','-nostdin','-stream_loop','-1','-f','rawvideo','-pixel_format',fmt,
              '-video_size',f'{width}x{height}','-i',src,'-filter_threads','1','-vf',graph,'-threads','1',
              '-c:v','rawvideo','-pix_fmt',fmt,'-frames:v',str(count),'-f','rawvideo','pipe:1']
        jobs.append(Job(fmt+'-'+graph.replace(',','-'),{arm:[exe,*args] for arm,exe in exes.items()},
                        partial(exact,expected),count,'frame'))
    return jobs,'The original gray read-only, copied writable and 16-bit Bayer vertical-flip graphs at 352×288. The original planar reverse and Bayer row-pair oracle qualify every returned pixel.'


ARCHIVED['vflip']=vflip


def player_events(products,work,case):
    import base64
    import json
    old=module(products,case,'play/clock/playback.py')
    exes={arm:products.exe(arm,'historical/'+case+'/'+side+'/ffplay')
          for arm,side in [('stock','stock'),('checked','vive')]}
    old.fixtures(exes['stock'].parent,work/'media')
    raw=(work/'media/clip.y4m').read_bytes()
    end=raw.index(b'\n')+1
    clip=work/'four-pictures.y4m'
    clip.write_bytes(raw[:end+4*(len(b'FRAME\n')+48*32*3//2)])
    tap=old.shim(work)
    commands={arm:[sys.executable,HERE/'player_events.py',old.__file__,exe,clip,tap] for arm,exe in exes.items()}
    def observation(path):
        return base64.b64decode(json.loads(path.read_text())['displayed'])
    def intervals(path):
        row=json.loads(path.read_text())
        return {key:row[key] for key in ('frames','screen_intervals_ms','player_wall_ms')}
    return [Job('four-presentations',commands,observation,4,'source picture',intervals)], 'Four original 48×32 pictures at 10 Hz, actual FFplay and SDL dummy software renderer. The original SDL capture records the timing of each screen presentation and every RGBA pixel. Compare output pictures before reading interval samples.'


ARCHIVED.update({case:partial(player_events,case=case) for case in ('play-clock','play-refresh')})
