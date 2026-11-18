"""Compare H.264 chroma motion compensation with stock callbacks and real decoder pictures."""
import argparse
import collections
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent)]
import fixtures
from native_build import NAMES, OUT, REPO
from h264_idct_check import decode, link_line, run


def guard(tmp, stock, build, runtime, cc):
    flags=["-std=c11","-O1","-g","-fsanitize=address,undefined","-fno-sanitize-recover=all"]
    objs=[]
    for source, name in [(HERE/"guard.c","guard"),(stock/"src/libavcodec/h264chroma.c","reference"),
                         *[(build.parent/"link"/(n+".c"),n) for n in NAMES]]:
        obj=tmp/(name+".o")
        run(cc,*flags,"-DHAVE_AV_CONFIG_H","-I",stock,"-I",stock/"src","-I",HERE,"-I",runtime,
            "-c",source,"-o",obj)
        objs.append(obj)
    args=[a for a in link_line(stock) if a!="-Qunused-arguments" and
          not (a.startswith("fftools/") and a.endswith(".o"))]
    args[0]=cc
    i=args.index("ffmpeg_g")
    exe=tmp/"guard"
    args[i:i+1]=[str(exe),*map(str,objs),"-fsanitize=address,undefined"]
    run(*args,cwd=stock)
    return run(exe,capture_output=True,text=True).stdout.strip()


def traced(tmp, build, runtime, cc):
    source=(build/"src/libavcodec/h264_mb.c").read_text()
    marker="static av_always_inline void mc_dir_part("
    assert source.count(marker)==1
    source=source.replace(marker,"void vive_mc_reference(int,int,int,int,int,int,int,int,int,int);\n\n"+marker)
    for component in ("cb","cr"):
        marker=f"    chroma_op(dest_{component}, src_{component}, sl->mb_uvlinesize,"
        assert source.count(marker)==1
        source=source.replace(marker,
            "    vive_mc_reference(list, sl->ref_cache[list][scan8[n]], !!MB_FIELD(sl), pic->reference,\n"
            f"                      pic->parent==h->cur_pic_ptr, !!emu, {1 if component=='cb' else 2}, "
            "!!pic->parent->long_ref, h->cur_pic_ptr->poc, pic->poc);\n"+marker)
    instrumented=tmp/"h264_mb.c"
    instrumented.write_text(source)
    mb=tmp/"h264_mb.o"
    run(cc,"-O3","-std=c11","-fPIC","-DHAVE_AV_CONFIG_H","-I",build,"-I",build/"src",
        "-I",build/"src/libavcodec","-c",instrumented,"-o",mb)
    objs=[]
    for n in NAMES:
        obj=tmp/(n+"-trace.o")
        run(cc,"-O3","-std=c11","-fPIC","-I",runtime,f"-Dvive_{n}=vive_trace_{n}",
            "-c",build.parent/"link"/(n+".c"),"-o",obj)
        objs.append(obj)
    capture=tmp/"capture.o"
    run(cc,"-O3","-std=c11","-I",HERE,"-c",HERE/"capture.c","-o",capture)
    archive=tmp/"libvive_h264_mc_chroma.a"
    run("ar","rcs",archive,capture,*objs)
    args=link_line(build)
    exe=tmp/"ffmpeg"
    i=args.index("ffmpeg_g")
    args[i:i+1]=[str(exe),str(mb)]
    args[args.index("-lvive_h264_mc_chroma")]=str(archive)
    run(*args,cwd=build)
    return exe


RECORD=struct.Struct("<16Biiq")


def report(records):
    axes={k:collections.Counter() for k in ("depth","width","height","operation","reference_list","reference_index",
                                              "reference_structure","delayed_reference","component","field_macroblock","edge_emulated",
                                              "long_reference","current_picture_reference","overlapping_spans",
                                              "stride_bytes","picture_distance")}
    phases=0
    references=set()
    joint=collections.defaultdict(int)
    for (d,w,h,x,y,a,shared,negative,l,ri,field,reference,same,emu,component,longref,
         current_poc,ref_poc,stride) in RECORD.iter_unpack(records):
        assert d in (8,9,10,12,14) and w in (2,4,8) and h in (2,4,8,16)
        assert 0<=x<8 and 0<=y<8 and l in (0,1) and ri<48
        assert (reference & 3) in (1,2,3) and component in (1,2) and negative==(stride<0)
        vals=(d,w,h,("put","avg")[a],l,ri,reference&3,int(bool(reference&4)),component,field,emu,longref,same,shared,stride,
              ("past" if ref_poc<current_poc else "future" if ref_poc>current_poc else "same"))
        for (k,c),value in zip(axes.items(),vals):
            c[value]+=1
        phase=1<<(y*8+x)
        phases|=phase
        joint[f"{w}/{('put','avg')[a]}"]|=phase
        references.add((current_poc,ref_poc,l,ri))
    result={k:dict(sorted(v.items())) for k,v in axes.items()}
    result.update(calls=len(records)//RECORD.size,phase_mask=f"{phases:016x}",
                  width_role_phase_masks={k:f"{bits:016x}" for k,bits in sorted(joint.items())},
                  picture_reference_tuples=len(references))
    return result


def compare(tmp,stock,build,trace,path,fmt,frames,frame_bytes,evidence,oracle=None):
    original=decode(stock/"ffmpeg",path,fmt)
    actual=decode(build/"ffmpeg",path,fmt)
    events=tmp/(path.stem+".mc")
    events.write_bytes(b"")
    instrumented=decode(trace,path,fmt,{**os.environ,"VIVE_H264_MC_TRACE":str(events)})
    assert actual==original==instrumented and len(original)==frames*frame_bytes,path
    if evidence:
        (evidence/path.name).write_bytes(path.read_bytes())
        (evidence/events.name).write_bytes(events.read_bytes())
        (evidence/(path.stem+".rawvideo")).write_bytes(original)
    summary=dict(pixel_format=fmt,frames=frames,raw_bytes=len(original),**report(events.read_bytes()))
    if oracle:
        summary.update(oracle(original))
    return summary



def shared_consumers(stock, vive, samples):
    cases = [
        ("h264/direct-bff.mkv", ()), ("cavs/cavs.mpg", ()), ("real/rv30.rm", ()),
        ("vc1/ilaced_twomv.vc1", ()), ("ea-vp6/g36.vp6", ()),
        *(("mpeg2/matrixbench_mpeg2.lq1.mpg", ("-lowres", str(level))) for level in (1, 2, 3)),
    ]
    results = {}
    for sample, options in cases:
        args = ["-nostdin", "-v", "error", "-threads", "1", *options, "-i", samples / sample,
                "-map", "0:v:0", "-an", "-frames:v", "32", "-fps_mode", "passthrough",
                "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "-"]
        pixels = [subprocess.run([b / "ffmpeg", *args], stdout=subprocess.PIPE, check=True).stdout
                  for b in (stock, vive)]
        if not pixels[0] or pixels[0] != pixels[1]:
            raise ValueError(f"{sample} differs for {options}")
        results[" ".join((sample, *options))] = len(pixels[0])
    return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",required=True,type=Path)
    p.add_argument("--vive",type=Path,default=OUT/"vive")
    p.add_argument("--runtime",type=Path,default=REPO/"core/runtime")
    p.add_argument("--samples", type=Path, help="also compare the shared DSP consumers from the FATE sample tree")
    p.add_argument("--extended",type=Path,help="directory containing the retained H.264 reconstruction streams")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--json",type=Path)
    p.add_argument("--evidence",type=Path)
    a=p.parse_args()
    stock,build,runtime=a.stock.resolve(),a.vive.resolve(),a.runtime.resolve()
    if a.evidence: a.evidence.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        t=Path(folder)
        result=dict(sanitized=guard(t,stock,build,runtime,a.cc),streams={})
        if a.samples:
            result["shared_consumers"] = shared_consumers(stock,build,a.samples.resolve())
        trace=traced(t,build,runtime,a.cc)
        ref=json.loads((HERE.parent/"upstream/h264_pred_lossless_results.json").read_text())["streams"]
        jobs=[]
        for n in ("baseline","high","high10"):
            jobs.append((HERE.parent/"results/h264-idct/streams"/(n+".h264"),ref[n]))
        if a.extended:
            for n,r in ref.items():
                if n in ("baseline","high","high10"):
                    continue
                path=a.extended/(n+".h264")
                if not path.is_file():
                    p.error(f"missing reconstruction stream: {path}")
                jobs.append((path,r))
        for path,r in jobs:
            result["streams"][path.stem]=compare(t,stock,build,trace,path,r["pixel_format"],r["frames"],
                                                r["raw_bytes"]//r["frames"],a.evidence)
        groups=8
        for depth,chroma in [(d,1) for d in (8,9,10,12,14)]+[(10,2)]:
            fmt=("yuv420p" if chroma==1 else "yuv422p") + ("" if depth==8 else f"{depth}le")
            frame_bytes=fixtures.WIDTH*fixtures.HEIGHT*(3 if chroma==1 else 4)//2*(1+(depth>8))
            path=t/f"phases-{fmt}.h264"
            path.write_bytes(fixtures.stream(depth,chroma,groups))
            row=compare(t,stock,build,trace,path,fmt,groups*3,frame_bytes,a.evidence,
                        lambda raw: dict(raw_anchor_samples=2*groups*frame_bytes//(1+(depth>8)),
                                         independent_b_chroma_samples=fixtures.check_original_pixels(
                                             raw,depth,chroma,groups)))
            mask="ffffffffffffffff" if chroma==1 else "00ff00ff00ff00ff"
            assert row["width_role_phase_masks"]=={f"{w}/{role}":mask for w in (2,4,8) for role in ("put","avg")}
            assert set(row["long_reference"])=={0,1} and set(row["picture_distance"])=={"past","future"}
            result["streams"][path.stem]=row
        for depth,chroma in ((8,1),(10,2)):
            fmt="yuv420p" if chroma==1 else "yuv422p10le"
            frame_bytes=fixtures.WIDTH*fixtures.HEIGHT*(3 if chroma==1 else 4)//2*(1+(depth>8))
            path=t/f"complementary-{fmt}.h264"
            path.write_bytes(fixtures.field_stream(depth,chroma))
            row=compare(t,stock,build,trace,path,fmt,1,frame_bytes,a.evidence,
                        lambda raw: dict(independent_field_samples=fixtures.check_field_pixels(raw,depth,chroma)))
            assert row["current_picture_reference"]=={1:row["calls"]} and row["overlapping_spans"][1]>0
            result["streams"][path.stem]=row
        data=json.dumps(result,indent=2)+"\n"
        if a.json: a.json.write_text(data)
        print(data,end="")


if __name__=="__main__":
    main()
