"""Exercise the registered libavformat MOV callback through stock and checked tools."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import fixtures
from registered.build import NAMES
from check import invoke, public_args


def subtitle_tables(ffmpeg, work):
    srt = work / "titles.srt"
    srt.write_text("1\n00:00:00,000 --> 00:00:00,200\na\n\n2\n00:00:00,400 --> 00:00:00,600\nxyz\n\n"
                   "3\n00:00:00,800 --> 00:00:01,000\nfive!\n\n")
    regular = work / "titles-stsz.mp4"
    invoke([ffmpeg, "-v", "error", "-y", "-f", "srt", "-i", srt, "-c:s", "mov_text", regular])
    original = regular.read_bytes()
    path = [b"moov", b"trak", b"mdia", b"minf", b"stbl", b"stsz"]
    values = []
    def compact(payload, width):
        flags, fixed, n = struct.unpack_from(">III", payload)
        sizes = struct.unpack_from(f">{n}I", payload, 12)
        assert not flags and not fixed and n == len(sizes) and max(sizes) <= 15
        values[:] = sizes
        if width == 4:
            raw = bytes((sizes[i] << 4) | (sizes[i+1] if i+1 < n else 0) for i in range(0, n, 2))
        else:
            raw = b"".join(v.to_bytes(width//8, "big") for v in sizes)
        return fixtures.box(b"stz2", bytes(7)+bytes([width])+struct.pack(">I", n)+raw)
    result = [regular]
    for width in (4, 8, 16, 32):
        data, count = fixtures.rewrite(original, path, lambda body: compact(body, width))
        assert count == 1
        out = work / f"titles-stz2-{width}.mp4"
        out.write_bytes(data)
        result.append(out)
    return result, values


def packets(ffprobe, path, pipe=False):
    args = [ffprobe, "-v", "error", "-show_packets", "-show_streams", "-show_data", "-of", "json",
            "pipe:0" if pipe else path]
    p = invoke(args, path.read_bytes() if pipe else None, check=False)
    return p.returncode, json.loads(p.stdout), p.stderr


def direct(build, work):
    so = work / "sizes.so"
    invoke([os.environ.get("CC", "cc"), "-shared", build / "link-vive/mov_unpack_sizes.o", "-o", so])
    function = ctypes.CDLL(str(so)).vive_mov_unpack_sizes
    u8 = ctypes.POINTER(ctypes.c_ubyte)
    u64 = ctypes.c_uint64
    function.argtypes = [u8,ctypes.c_size_t,u8,ctypes.c_size_t,u64,u64,u64,u64,ctypes.POINTER(u64)]
    function.restype = ctypes.c_bool
    total = 0
    for width in (4,8,16,32):
        top = (1<<width)-1
        for n in (1,2,5,17):
            sizes = [((i*59345+9) & top) for i in range(n)]
            sizes[-1] = top
            raw = (bytes((v << 4) | (sizes[i+1] if i+1<n else 0) for i,v in enumerate(sizes) if i%2==0)
                   if width == 4 else b"".join(v.to_bytes(width//8, "big") for v in sizes))
            data = (ctypes.c_ubyte*len(raw)).from_buffer_copy(raw)
            for big in (False,True):
                dst = (ctypes.c_ubyte*(n*4))()
                result = u64()
                args = (data,len(raw),dst,len(dst),n,width,big,31,ctypes.byref(result))
                assert function(*args) and result.value == sum(sizes)+31
                assert bytes(dst) == b"".join(v.to_bytes(4, "big" if big else "little") for v in sizes)
                assert not function(data,len(raw)-1,dst,len(dst),n,width,big,31,ctypes.byref(result))
                assert not function(data,len(raw),dst,len(dst)-1,n,width,big,31,ctypes.byref(result))
                assert not function(data,len(raw),dst,len(dst),n,width,big,2**63-1,ctypes.byref(result))
                total += 1
    return {"successful_arrays": total, "refusals": 3*total, "orders": ["little","big"], "widths": [4,8,16,32]}


def qualify(build, stock_gen, work, seed_encoder):
    work.mkdir(parents=True, exist_ok=True)
    provenance = {}
    for mode in ("stock","vive","mutant"):
        root=build/mode
        label=invoke([root/"ffprobe","-version"]).stdout.decode().splitlines()
        assert label[0].startswith("ffprobe version 8.1.1 ")
        imports=invoke(["nm","-u",root/"libavformat/mov.o"]).stdout.decode().splitlines()
        owned = {"vive_" + name for name in NAMES}
        selected = sorted({s.split()[-1].lstrip("_") for s in imports if s.split()} & owned)
        assert set(selected) == (set() if mode == "stock" else owned)
        provenance[mode] = {"tool": label[0], "mov_object_imports": selected}
    assert invoke([stock_gen/"ffmpeg","-version"]).stdout.startswith(b"ffmpeg version 8.1.1 ")
    seed=work/"seed.mp4";fixtures.video_seed(seed_encoder,seed)
    av=[seed,*fixtures.build(stock_gen,work,seed)]
    subtitles, sizes = subtitle_tables(stock_gen/"ffmpeg", work)
    results=[]
    copies=0
    for path in [*av,*subtitles]:
        record={"name":path.name,"packets":[]}
        for pipe in (False,True):
            variants=[packets(build/mode/"ffprobe",path,pipe) for mode in ("stock","vive")]
            assert variants[0][:2] == variants[1][:2], (path.name,pipe)
            assert variants[0][0] == 0
            value=variants[0][1]
            record["packets"].append(len(value.get("packets", [])))
        for stream in value["streams"]:
            st = stream["index"]
            formats = ["data","adts"] if stream["codec_name"] == "aac" else ["data"]
            for fmt in formats:
                args = public_args(path, "0:"+str(st), fmt)
                a,b = [invoke([build/mode/"ffmpeg",*args]) for mode in ("stock","vive")]
                assert a.stdout == b.stdout, (path,st,fmt)
                copies+=1
        results.append(record)
    control=subtitles[1]
    normal=packets(build/"stock/ffprobe",control)[1]["packets"]
    altered=packets(build/"mutant/ffprobe",control)[1].get("packets",[])
    original=[int(p["size"]) for p in normal];changed=[int(p["size"]) for p in altered]
    assert original != changed and changed and changed[0] == original[0]//2
    # Both builds retain FFmpeg's normal response to an invalid stz2 width.
    broken=bytearray(control.read_bytes()); at=broken.index(b"stz2")+4+7;broken[at]=6
    invalid=work/"invalid-width.mp4";invalid.write_bytes(broken)
    errors=[packets(build/mode/"ffprobe",invalid) for mode in ("stock","vive")]
    assert errors[0][:2] == errors[1][:2] and all(b"Invalid sample field size" in x[2] for x in errors)
    return {"ffmpeg":"8.1.1","upstream":"239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "profiles":provenance,"files":results,
            "stock_stream_copies":copies,"subtitle_table_sizes":sizes,"direct":direct(build,work),
            "invalid_width_exit":errors[0][0],"mutant":{"stock_packet_sizes":original,"changed_packet_sizes":changed}}


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build",type=Path,required=True)
    ap.add_argument("--fixture-stock",type=Path,required=True)
    ap.add_argument("--seed-encoder",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    report=qualify(a.build.resolve(),a.fixture_stock.resolve(),a.work.resolve(),a.seed_encoder.resolve())
    a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(len(report["files"]),"paired files,",report["stock_stream_copies"],"stream copies")
