"""Generate small real H.264/AAC sample-table and fragment fixtures."""
from pathlib import Path
import struct
import subprocess

HERE=Path(__file__).resolve().parent


def run(args,body=None):
    p=subprocess.run(args,input=body,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=40)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.stderr.decode(errors="replace")[-1800:]))
    return p.stdout


def source_planes(width=64,height=40,frames=19):
    planes=[(width,height),(width//2,height//2),(width//2,height//2)]
    result=bytearray()
    for n in range(frames):
        for ch,(w,h) in enumerate(planes):
            for y in range(h):
                for x in range(w):
                    v=(x*5+y*7+n*13+ch*61+((x+n)//9)*17)^((y//5+x//7)*11)
                    result.append(16+v%220)
    return bytes(result)


def source_pcm(frames=38911):
    return b"".join(struct.pack("<hh",(n*251+n//37*199)%65536-32768,
                                (n*113+n//53*71)%65536-32768) for n in range(frames))


def video_seed(encoder,dst):
    # This one isolated encoder input establishes real I/P/B presentation order.
    # Every subsequent container operation and oracle uses the pinned stock build.
    run([encoder,"-v","error","-y","-f","rawvideo","-pixel_format","yuv420p",
         "-video_size","64x40","-framerate","24000/1001","-i","pipe:0","-frames:v","19",
         "-c:v","libx264","-threads:v","1","-profile:v","high","-crf","18","-g","8","-bf","2",
         "-x264-params","b-adapt=0:b-pyramid=none:scenecut=0","-video_track_timescale","90000",
         "-movflags","+faststart","-f","mp4",dst],source_planes())


def boxes(data,start,end):
    pos=start
    while pos<end:
        if end-pos<8:raise ValueError("short box header")
        n,tag=struct.unpack_from(">I4s",data,pos);head=8
        if n==1:
            if end-pos<16:raise ValueError("short large-size field")
            n=struct.unpack_from(">Q",data,pos+8)[0];head=16
        elif not n:n=end-pos
        if n<head or pos+n>end:raise ValueError("box outside parent")
        yield tag,pos,pos+head,pos+n
        pos+=n


def box(tag,body):
    return struct.pack(">I4s",len(body)+8,tag)+body


def rewrite(data,trail,operation):
    tag=trail[0];out=bytearray();matched=0
    for name,lo,payload,hi in boxes(data,0,len(data)):
        if name==tag:
            inner=data[payload:hi]
            if len(trail)==1:
                out+=operation(inner);matched+=1
            else:
                new,found=rewrite(inner,trail[1:],operation)
                out+=box(name,new);matched+=found
        else:out+=data[lo:hi]
    return bytes(out),matched


def relocate_chunks(data, growth, tracks):
    """Adjust the prepare-time offsets when a front moov changes size."""
    if not growth:
        return data

    def relocate(body):
        count = int.from_bytes(body[4:8], "big")
        offsets = struct.unpack_from(f">{count}I", body, 8)
        return box(b"stco", body[:8] + struct.pack(f">{count}I", *(pos + growth for pos in offsets)))

    data, count = rewrite(data, [b"moov", b"trak", b"mdia", b"minf", b"stbl", b"stco"], relocate)
    assert count == tracks
    return data


def wide_offsets(body):
    version_flags,count=struct.unpack_from(">II",body)
    if version_flags or len(body)!=8+count*4:raise ValueError("unexpected stco")
    offsets=struct.unpack_from(f">{count}I",body,8)
    return box(b"co64",struct.pack(">II",0,count)+b"".join(struct.pack(">Q",v) for v in offsets))


def compact_sizes(body):
    flags,constant,count=struct.unpack_from(">III",body)
    if flags or constant or len(body)!=12+4*count:raise ValueError("unexpected variable stsz")
    sizes=struct.unpack_from(f">{count}I",body,12)
    width=8 if max(sizes,default=0)<=255 else 16
    return box(b"stz2",bytes(7)+bytes([width])+struct.pack(">I",count)+
               b"".join(v.to_bytes(width//8,"big") for v in sizes))


def build(stock,work,video):
    work.mkdir(parents=True,exist_ok=True)
    ff=stock/"ffmpeg";pcm=work/"source.s16";pcm.write_bytes(source_pcm())
    def mux(name,inputs,maps,flags=None,more=()):
        path=work/name
        run([ff,"-v","error","-y",*inputs,*[v for spec in maps for v in ("-map",spec)],
             "-c:v","copy","-c:a","aac","-b:a","96k","-threads:a","1","-video_track_timescale","90000",
             *more,*(["-movflags",flags] if flags else []),path])
        return path
    raw=["-f","s16le","-ar","44100","-ac","2","-i",pcm]
    both=["-i",video,*raw]
    tail=mux("tail.mp4",both,["0:v:0","1:a:0"])
    fast=mux("fast.mp4",both,["1:a:0","0:v:0"],"+faststart")
    delayed=mux("empty-edit.mp4",["-itsoffset","0.250","-i",video,*raw],["0:v:0","1:a:0"],"+faststart")
    negative=mux("negative-ctts.mp4",both,["0:v:0","1:a:0"],"+faststart+negative_cts_offsets")
    frag=mux("fragments.mp4",both,["0:v:0","1:a:0"],"+empty_moov+default_base_moof+frag_keyframe",
             more=["-frag_duration","180000"])
    signed=mux("signed-fragments.mp4",both,["1:a:0","0:v:0"],
                "+empty_moov+default_base_moof+frag_keyframe+negative_cts_offsets",more=["-frag_duration","140000"])
    # mdat precedes moov, so resizing the tail tables preserves every stored offset.
    original=tail.read_bytes()
    layout=list(boxes(original,0,len(original)))
    assert next(v[1] for v in layout if v[0]==b"mdat")<next(v[1] for v in layout if v[0]==b"moov")
    wide,count=rewrite(original,[b"moov",b"trak",b"mdia",b"minf",b"stbl",b"stco"],wide_offsets)
    assert count==2
    packed,count=rewrite(wide,[b"moov",b"trak",b"mdia",b"minf",b"stbl",b"stsz"],compact_sizes)
    assert count==2
    special=work/"co64-compact-sizes.mp4";special.write_bytes(packed)
    return [tail,fast,delayed,negative,frag,signed,special]
