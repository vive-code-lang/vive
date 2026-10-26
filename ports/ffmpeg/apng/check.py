"""Compare standalone APNG frames and packet clocks with pinned stock FFmpeg and its registered Vive scanlines."""
import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from fixtures import compare_bytes, verify_reference
from png_check import planes, scanlines
from png_file_check import assemble, chunks
from reference import RELEASE, REVISION, ROOT


@dataclass(frozen=True)
class Frame:
    w: int
    h: int
    x: int
    y: int
    num: int
    den: int
    dispose: int
    blend: int
    seed: int

    def control(self):
        return (self.w, self.h, self.x, self.y, self.num, self.den, self.dispose, self.blend)


def grid(f, color, depth):
    rows = planes(f.w, f.h, color, depth, f.seed)
    if color in (4, 6):
        alpha = (0, 255, 1, 151, 254, 0, 77)
        for y, row in enumerate(rows):
            for x, px in enumerate(row):
                a = alpha[(x + 3*y + f.seed) % len(alpha)]
                row[x] = (*px[:-1], a * (257 if depth == 16 else 1))
    return rows


def frames(w=13, h=9, first_dispose=0, first_blend=0):
    return [Frame(w,h,0,0,1,6,first_dispose,first_blend,7),
            Frame(7,5,2,2,1,3,0,1,16), Frame(5,4,1,1,3,0,1,0,3),
            Frame(7,4,w-7,h-4,0,0,2,1,11), Frame(2,3,3,2,3,7,2,0,10),
            Frame(4,7,2,1,7,60,1,1,50), Frame(w,h,0,0,11,1000,1,1,21),
            Frame(5,2,7,6,1,64,0,0,23)]


def records(w, h, fs, plays=1, adam=0, poster=False, color=6, depth=8, metadata=()):
    result = [(b'IHDR', struct.pack('>IIBBBBB',w,h,depth,color,0,0,adam)),
              (b'acTL', struct.pack('>II',len(fs),plays)), *metadata]
    if poster:
        canvas = Frame(w,h,0,0,0,0,0,0,99)
        data = zlib.compress(scanlines(grid(canvas,color,depth),color,depth,adam,4)[0]); result.append((b'IDAT',data))
    seq = 0
    for i, f in enumerate(fs):
        result.append((b'fcTL',struct.pack('>IIIIIHHBB',seq,*f.control()))); seq += 1
        data = zlib.compress(scanlines(grid(f,color,depth),color,depth,adam,i%5)[0])
        for part in (data[:2], data[2:3], data[3:]):
            if i == 0 and not poster:
                result.append((b'IDAT',part))
            else:
                result.append((b'fdAT',struct.pack('>I',seq)+part)); seq += 1
    return [*result, (b'IEND', b'')]


def encoder_input(w,h,plays,fs,pred,adam,poster=False):
    def raw(f): return bytes(v for row in grid(f,6,8) for px in row for v in px)
    preview = raw(Frame(w,h,0,0,0,0,0,0,99)) if poster else b''
    data = bytearray(struct.pack('=7Q',w,h,plays,len(fs),pred,adam,len(preview)) + preview)
    for f in fs:
        samples = raw(f)
        data += struct.pack('=9Q',*f.control(),len(samples)) + samples
    return bytes(data)


def run(*args, payload=None, check=True):
    p = subprocess.run(list(map(str,args)),input=payload,capture_output=True,timeout=120)
    if check and p.returncode:
        raise RuntimeError(f'{args}: {p.returncode}: {p.stderr.decode(errors="replace")}')
    return p


def build(native, tmp, sanitize):
    sources = []
    for module, names in [(HERE/'parse.vive',('apng_info','apng_plan','apng_frame')),
                          (HERE/'extract.vive',('apng_static',)),
                          (HERE/'compose.vive',('apng_compose','apng_reset','apng_mode')),
                          (HERE/'encode.vive',('apng_prefix','apng_encode_control','apng_encode_data')),
                          (PORT/'png_file.vive',('png_file_plan','png_file_collect','png_file_render')),
                          (PORT/'png_encode.vive',('png_encode_plan','png_encode_prefix','png_encode_pass','png_encode_row','png_encode_chunk'))]:
        for name in names:
            unit = tmp/(name+'.c')
            unit.write_bytes(run(native,'export',module,name,'vive_'+name).stdout)
            sources.append(unit)
    driver = tmp/'apng-driver'
    flags = ['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else ['-O3']
    run('cc','-std=c11',*flags,'-I',ROOT/'core/runtime',HERE/'check_driver.c',HERE/'decode.c',HERE/'encode.c',
        PORT/'png_file.c',PORT/'png_output.c',*sources,'-lz','-o',driver)
    return driver


def stock_frames(ffmpeg, path, input_data=None, loop=None, limit=None):
    args = ['-v','error','-xerror','-threads','1','-f','apng']
    if loop is not None: args += ['-ignore_loop',str(0 if loop else 1),'-nofind_stream_info']
    args += ['-i',path if input_data is None else 'pipe:0','-fps_mode','passthrough','-threads','1','-pix_fmt','rgba']
    if limit: args += ['-frames:v',str(limit)]
    return run(ffmpeg,*args,'-f','rawvideo','pipe:1',payload=input_data,check=False)


def stock_clock(ffmpeg, path):
    p = run(ffmpeg.with_name('ffprobe'),'-v','error','-f','apng','-show_packets','-show_streams',
            '-show_entries','packet=pts,duration:stream=time_base','-of','json',path)
    doc = json.loads(p.stdout)
    assert doc['streams'][0]['time_base'] == '1/100000'
    return [tuple(int(pkt[k]) for k in ('pts','duration')) for pkt in doc['packets']]


def independent_clock(fs):
    pts, result = 0, []
    for f in fs:
        num, den = (f.num, f.den or 100) if f.num else (1,15)
        ticks = (2*num*100000+den)//(2*den)
        result.append((pts,ticks)); pts += ticks
    return result


def decoded(driver, stream, w, h, count, plays, fs=None, expect=True):
    cap = w*h*4*count
    result = run(driver,'decode',cap,count,payload=stream,check=False)
    if not expect:
        assert result.returncode == 1 and not result.stdout, result.stderr
        return
    assert result.returncode == 0, result.stderr
    head = struct.unpack_from('=5Q',result.stdout)
    assert head == (w,h,count,plays,cap), head
    controls = [struct.unpack_from('=10Q',result.stdout,40+i*80) for i in range(count)]
    if fs: assert [f.control() for f in fs] == [r[:8] for r in controls]
    return result.stdout[40+80*count:], [r[-2:] for r in controls]


def accepted(driver, peers, tmp, label, stream, w, h, count, plays, fs=None, pipe=False):
    pix, clock = decoded(driver,stream,w,h,count,plays,fs)
    if fs: assert clock == independent_clock(fs), (label,clock,independent_clock(fs))
    path = tmp/(label+'.apng'); path.write_bytes(stream)
    for peer in peers:
        p = stock_frames(peer,path)
        assert not p.returncode, (label,peer,p.stderr)
        compare_bytes(label,pix,p.stdout)
        assert clock == stock_clock(peer,path), (label,clock,stock_clock(peer,path))
        if pipe:
            p = stock_frames(peer,path,stream)
            assert not p.returncode, (label,peer,p.stderr)
            compare_bytes('pipe-'+label,pix,p.stdout)
    return pix,clock


def malformed(fs):
    rec = records(13,9,fs)
    ids = [i for i,(k,_) in enumerate(rec) if k==b'IDAT']; ctls=[i for i,(k,_) in enumerate(rec) if k==b'fcTL']; fdats=[i for i,(k,_) in enumerate(rec) if k==b'fdAT']
    def altered(at,off,fmt,value):
        items = rec.copy(); k,b = items[at]; buf = bytearray(b); struct.pack_into(fmt,buf,off,value); items[at]=(k,buf); return assemble(items)
    cases = {'count-zero':altered(1,0,'>I',0), 'count-plus-one':altered(1,0,'>I',len(fs)+1),
             'duplicate-control':assemble(rec[:2]+[rec[1]]+rec[2:]), 'late-control':assemble(rec[:1]+rec[2:ids[-1]+1]+rec[1:2]+rec[ids[-1]+1:]),
             'missing-control':assemble(rec[:1]+rec[2:]), 'bad-first-sequence':altered(ctls[0],0,'>I',1),
             'gap-fdat':altered(fdats[1],0,'>I',99), 'duplicate-fdat':altered(fdats[1],0,'>I',2),
             'gap-fctl':altered(ctls[-1],0,'>I',255), 'fctl-length':assemble(rec[:ctls[1]]+[(b'fcTL',rec[ctls[1]][1][:-1])]+rec[ctls[1]+1:]),
             'fdat-without-sequence':assemble(rec[:fdats[-1]]+[(b'fdAT',b'123')]+rec[fdats[-1]+1:]),
             'zero-width':altered(ctls[1],4,'>I',0),'overflowing-x':altered(ctls[1],12,'>I',0xffffffff),
             'offset-below-canvas':altered(ctls[-1],16,'>I',9),'default-subrect':altered(ctls[0],4,'>I',12),
             'invalid-disposal':altered(ctls[1],24,'B',3),'invalid-blend':altered(ctls[1],25,'B',2),
             'default-data-interrupted':assemble(rec[:ids[1]]+[(b'tEXt',b'x\0y')]+rec[ids[1]:]),
             'unknown-critical':assemble(rec[:-1]+[(b'TEST',b'')]+rec[-1:]),
             'fdAT-before-fcTL':assemble(rec[:2]+[(b'fdAT',b'\0\0\0\0x')]+rec[2:]),
             'no-default-data':assemble([item for item in rec if item[0]!=b'IDAT']),
             'last-zlib-truncated':assemble(rec[:fdats[-1]]+[(b'fdAT',rec[fdats[-1]][1][:-3])]+rec[fdats[-1]+1:]),
             'last-no-data':assemble(rec[:ctls[-1]+1]+rec[-1:]),'bytes-after-iend':assemble(rec)+b'x',
             'truncated-iend':assemble(rec)[:-1], 'truncated-early':assemble(rec)[:31]}
    corrupt = bytearray(assemble(rec)); corrupt[-13] ^= 1; cases['last-fdat-crc'] = bytes(corrupt)
    bad = rec.copy()
    scan = scanlines(grid(fs[-1],6,8),6,8,0,(len(fs)-1)%5)[0]
    payload = zlib.compress(b'\x05' + scan[1:])
    for i,part in zip(fdats[-3:],(payload[:2],payload[2:3],payload[3:])): bad[i]=(b'fdAT',bad[i][1][:4]+part)
    cases['last-filter-invalid'] = assemble(bad)
    poster = records(13,9,fs,poster=True); i = next(i for i,(k,_) in enumerate(poster) if k==b'IDAT'); poster[i]=(b'IDAT',b'wrong'); cases['invalid-hidden-poster'] = assemble(poster)
    return cases


FATE_FILES = ('clock.png','o_sample.png','apng_out_of_order_frames.png','015.png','alogo.png')
FATE_TARGETS = ('apng-clock','apng-osample','apng-dispose-previous','apng-dispose-background',
                'apng-dispose-background2','lavf-apng','copy-apng')


def png_metadata(stream):
    rec = list(chunks(stream)); w,h = struct.unpack('>II',rec[0][1][:8]); count,plays = struct.unpack('>II',next(b for k,b in rec if k==b'acTL'))
    specs = [Frame(*struct.unpack('>IIIIIHHBB',b)[1:],0) for k,b in rec if k==b'fcTL']
    return w,h,count,plays,specs


def inspect_encoded(stream):
    pos, sequence, idats, fdats = 8, [], 0, 0
    for kind, data in chunks(stream):
        if kind in (b'fcTL',b'fdAT'): sequence.append(int.from_bytes(data[:4],'big'))
        idats += kind==b'IDAT'; fdats += kind==b'fdAT'
        crc_pos = pos+8+len(data)
        assert int.from_bytes(stream[crc_pos:crc_pos+4],'big') == zlib.crc32(kind+data)
        pos = crc_pos + 4
    assert pos == len(stream) and sequence == list(range(len(sequence))) and idats > 0
    return idats, fdats


def exercise(driver, peers, tmp, fate_suite, fate_builds):
    accepted_cases, encoded_cases, fate = [], [], []
    w,h=13,9
    for adam in (0,1):
        for poster in (False,True):
            for dispose in (0,1,2):
                for blend in (0,1):
                    fs=frames(first_dispose=dispose,first_blend=blend)
                    label=f'ops-adam{adam}-poster{int(poster)}-first{dispose}{blend}'
                    stream=assemble(records(w,h,fs,adam=adam,poster=poster))
                    accepted(driver,peers,tmp,label,stream,w,h,len(fs),1,fs,pipe=True); accepted_cases.append(label)
    fs=frames()
    for color, depths in {0:(2,4,8,16),2:(8,16),3:(1,2,4,8),4:(8,16),6:(8,16)}.items():
        for depth in depths:
            for adam in (0,1):
                meta=[]; specs=fs
                if color==3:
                    entries=2**depth; meta=[(b'PLTE',bytes((k*37+17*c)&255 for k in range(entries) for c in (1,2,3))),
                                             (b'tRNS',bytes((k*79)&255 for k in range(entries)))]
                if depth<8: specs=[replace(f,x=0) for f in specs]
                if depth==16 and color in (4,6): specs=[replace(f,blend=0) for f in specs]
                label=f'color{color}-depth{depth}-adam{adam}';stream=assemble(records(w,h,specs,depth=depth,color=color,adam=adam,metadata=meta))
                accepted(driver,peers,tmp,label,stream,w,h,len(fs),1,specs); accepted_cases.append(label)
    for color in (0,2):
        for depth in (8,16):
            specs=fs if depth==8 else [replace(f,blend=0) for f in fs]
            key=grid(specs[0],color,depth)[0][0];meta=[(b'tRNS',b''.join(struct.pack('>H',v) for v in key))]
            label=f'key-color{color}-depth{depth}';stream=assemble(records(w,h,specs,color=color,depth=depth,adam=1,metadata=meta))
            accepted(driver,peers,tmp,label,stream,w,h,len(fs),1,specs); accepted_cases.append(label)

    for pred in range(6):
        for adam in (0,1):
            for poster in (False,True):
                plays=(1,0,3)[pred%3]; label=f'encode-{pred}-adam{adam}-poster{int(poster)}'
                stream=run(driver,'encode',payload=encoder_input(w,h,plays,fs,pred,adam,poster)).stdout
                idats,fdats=inspect_encoded(stream);assert fdats>=len(fs)-1
                pix,clk=accepted(driver,peers,tmp,label,stream,w,h,len(fs),plays,fs)
                reference=assemble(records(w,h,fs,plays=plays,adam=adam,poster=poster))
                expected,expected_clock=decoded(driver,reference,w,h,len(fs),plays,fs)
                compare_bytes(label+' input patches',pix,expected); assert clk==expected_clock
                encoded_cases.append(label)
    # Incompressible neighboring rows force multiple IDAT/fdAT chunks per frame.
    wide=[Frame(241,141,0,0,1,20,0,0,19),Frame(205,115,26,18,3,40,2,1,23)]
    stream=run(driver,'encode',payload=encoder_input(241,141,1,wide,5,1)).stdout
    idats,fdats=inspect_encoded(stream); assert idats>1 and fdats>1
    accepted(driver,peers,tmp,'split-encoded',stream,241,141,2,1,wide);encoded_cases.append('split-encoded')

    loops={}
    for plays in (0,1,2,3):
        stream=assemble(records(w,h,fs,plays=plays)); label=f'plays-{plays}'
        pix,_=accepted(driver,peers,tmp,label,stream,w,h,len(fs),plays,fs)
        # Bounded infinite-loop evidence; nonzero counts must reach EOF on their own.
        wanted=(2*len(fs)+2 if not plays else plays*len(fs)); limit=wanted if not plays else wanted+1
        for peer in peers:
            r=stock_frames(peer,tmp/(label+'.apng'),loop=True,limit=limit)
            assert not r.returncode, r.stderr
            compare_bytes(label+' repeats',r.stdout,(pix*4)[:wanted*w*h*4])
        loops[str(plays)]=wanted

    failures=malformed(fs)
    for name,data in failures.items():
        result=run(driver,'decode',w*h*4*len(fs),len(fs),payload=data,check=False)
        assert result.returncode==1 and not result.stdout,(name,result.returncode,result.stderr)
    sample=assemble(records(w,h,fs))
    for cap,slots in ((w*h*4*len(fs)-1,len(fs)),(w*h*4*len(fs),len(fs)-1)):
        r=run(driver,'decode',cap,slots,payload=sample,check=False);assert r.returncode==1 and not r.stdout
    r=run(driver,'decode',w*h*4*len(fs),0,payload=sample); pix,_=decoded(driver,sample,w,h,len(fs),1)
    compare_bytes('optional timing',r.stdout[40:],pix)
    refused_encodings={
        'late-rectangle':[ *fs[:-1], replace(fs[-1],x=w)],
        'late-operation':[ *fs[:-1], replace(fs[-1],dispose=3)],
        'late-delay':[ *fs[:-1], replace(fs[-1],den=65536)],
        'first-rectangle':[replace(fs[0],w=w-1),*fs[1:]]}
    for name,specs in refused_encodings.items():
        r=run(driver,'encode',payload=encoder_input(w,h,1,specs,4,0),check=False);assert r.returncode==1 and not r.stdout,(name,r.stderr)
    for name,request in [('plays-overflow',encoder_input(w,h,1<<32,fs,4,0)),('invalid-pred',encoder_input(w,h,1,fs,6,0))]:
        r=run(driver,'encode',payload=request,check=False);assert r.returncode==1 and not r.stdout,(name,r.stderr)

    profiles={'one-bit-grayscale':records(w,h,fs,color=0,depth=1),
              'sixteen-bit-alpha-nonkey-over':records(w,h,fs,color=6,depth=16),
              'first-subrect-after-poster':records(w,h,[replace(fs[0],w=5,h=4,x=2),*fs[1:]],poster=True)}
    for label,rec in profiles.items():
        stream=assemble(rec);decoded(driver,stream,w,h,len(fs),1,expect=False)
        path=tmp/(label+'.apng');path.write_bytes(stream)
        for peer in peers: assert stock_frames(peer,path).returncode != 0,label

    # Pinned pngdec writes packed P-frame scanlines at a byte x offset before it
    # expands the entire row. Reads before that address can depend on reused
    # native frame storage. Preserve logical samples and record repeatability.
    packed={}
    for color,depth in ((0,2),(0,4),(3,1),(3,2),(3,4)):
        pal=tuple(bytes(((k*37+5)&255,(k*59+11)&255,(k*79+13)&255,255)) for k in range(1<<depth))
        meta=[(b'PLTE',b''.join(p[:3] for p in pal))] if color==3 else []
        pair=[replace(f,dispose=0,blend=0) for f in fs[:2]]
        stream=assemble(records(w,h,pair,color=color,depth=depth,metadata=meta)); own,_=decoded(driver,stream,w,h,2,1,pair)
        canvas=bytearray(w*h*4);expected=bytearray()
        for f in pair:
            for j,row in enumerate(grid(f,color,depth)):
                for i,(index,) in enumerate(row):
                    at=((f.y+j)*w+f.x+i)*4; gray=255*index//((1<<depth)-1)
                    canvas[at:at+4]=pal[index] if color==3 else bytes((gray,gray,gray,255))
            expected+=canvas
        label=f'packed-color{color}-depth{depth}';compare_bytes(label,own,expected);path=tmp/(label+'.apng');path.write_bytes(stream)
        distinct=[]
        for peer in peers:
            stocks=[stock_frames(peer,path) for _ in range(6)];assert all(not r.returncode for r in stocks)
            assert all(r.stdout!=own for r in stocks),label
            distinct.append(len({r.stdout for r in stocks}))
        packed[label]={'runs_per_binary':6,'stock_distinct_outputs':distinct[0],'registered_distinct_outputs':distinct[1]}

    history=assemble(records(w,h,fs,color=0,depth=2));path=tmp/'packed-gray2-eight-frames.apng';path.write_bytes(history)
    packed_history={}
    for name,peer in zip(('stock','registered'),peers):
        runs=[stock_frames(peer,path) for _ in range(8)];assert all(not r.returncode for r in runs)
        packed_history[name]={'runs':len(runs),'distinct_pixels':len({r.stdout for r in runs})}

    paths=[*(fate_suite/'apng'/name for name in FATE_FILES),fate_builds/'stock/tests/data/lavf/lavf.apng']
    for i,path in enumerate(paths):
        stream=path.read_bytes();w,h,n,plays,specs=png_metadata(stream)
        label='fate-'+path.stem; raw,clock=accepted(driver,peers,tmp,label,stream,w,h,n,plays,specs)
        # Transcode the displayed frames as independent full-canvas source
        # patches, retaining each original delay and the total play count.
        input=bytearray(struct.pack('=7Q',w,h,plays,n,4,i%2,0));stride=w*h*4
        for j,f in enumerate(specs):
            input+=struct.pack('=9Q',w,h,0,0,f.num,f.den,0,0,stride)+raw[j*stride:(j+1)*stride]
        encoded=run(driver,'encode',payload=input).stdout;inspect_encoded(encoded)
        new_raw,new_clock=accepted(driver,peers,tmp,label+'-transcoded',encoded,w,h,n,plays)
        compare_bytes(label+' transcode',raw,new_raw);assert clock==new_clock
        fate.append(dict(file=path.name,frames=n,plays=plays,pixel_bytes=len(raw),original_bytes=len(stream),encoded_bytes=len(encoded)))
    fate_targets={}
    for profile in ('stock','vive'):
        folder=fate_builds/profile/'tests/data/fate'
        for name in FATE_TARGETS:
            assert (folder/(name+'.rep')).read_text().split(':')[:2]==[name,'0'],(profile,name)
        fate_targets[profile]=list(FATE_TARGETS)
    return dict(stock_equal_decodes=accepted_cases,encoded_controls=encoded_cases,loop_frames=loops,
                transactional_malformed=list(failures),capacity_refusals=2,optional_timing=True,
                encoder_preflight_refusals=[*refused_encodings,'plays-overflow','invalid-pred'],
                shared_unsupported=list(profiles),packed_nonzero_x=packed,packed_gray2_eight_frame_history=packed_history,fate=fate,upstream_fate=fate_targets)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--stock',type=Path,required=True);p.add_argument('--registered',type=Path,required=True)
    p.add_argument('--fate-suite',type=Path,required=True)
    p.add_argument('--fate-builds',type=Path,required=True,help='directory containing stock/ and vive/ FATE builds')
    p.add_argument('--sanitize',action='store_true');p.add_argument('--results',type=Path)
    args=p.parse_args();peers=[args.stock.resolve(),args.registered.resolve()]
    for peer in peers: verify_reference(peer)
    with tempfile.TemporaryDirectory(prefix='vive-apng-') as scratch:
        tmp=Path(scratch);driver=build(args.native_c.resolve(),tmp,args.sanitize)
        result=exercise(driver,peers,tmp,args.fate_suite.resolve(),args.fate_builds.resolve())
    result.update(ffmpeg_release=RELEASE,ffmpeg_revision=REVISION,host=platform.system()+' '+platform.machine(),sanitized=args.sanitize)
    if args.results: args.results.write_text(json.dumps(result,indent=2)+'\n')
    print(f"APNG passed {len(result['stock_equal_decodes'])} source streams, {len(result['encoded_controls'])} emitted streams, "
          f"{len(result['transactional_malformed'])} malformed streams, and {sum(r['frames'] for r in result['fate'])} FATE frames in each direction.")


if __name__=='__main__': main()
