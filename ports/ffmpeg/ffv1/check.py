"""Qualify the registered FFV1 adaptive Rice symbol encoder and decoder."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"upstream"))
from build import CACHE, PIN
from qoi_upstream_check import link_line

OUT = CACHE/"ffv1-rice"


def diagnostic(checked,tmp):
    linkdir=checked.parent/"link"
    original=link_line(checked)
    cc=original[0]
    objects=[]
    for suffix in ("put","get"):
        obj=tmp/("actual_"+suffix+".o")
        subprocess.run([cc,"-O3","-std=c11","-fPIC",
                        "-Dvive_ffv1_rice_"+suffix+"=ffv1_actual_"+suffix,"-c",linkdir/("ffv1_rice_"+suffix+".c"),"-o",obj],check=True)
        objects.append(obj)
    shim=tmp/"dispatch.o"
    subprocess.run([cc,"-O2","-std=c11","-I",HERE,"-c",HERE/"dispatch.c","-o",shim],check=True)
    exe=tmp/"diagnostic-ffmpeg"
    original[original.index("ffmpeg_g")]=str(exe)
    at=original.index("-lvive_ffv1_rice")
    original[at:at]=[str(shim),*map(str,objects)]
    subprocess.run(original,cwd=checked,check=True)
    return exe


def observed(exe,args, data=None, refuse=None, success=True):
    env=dict(os.environ)
    if refuse:env["VIVE_FFV1_RICE_REFUSE"]=refuse
    else:env.pop("VIVE_FFV1_RICE_REFUSE",None)
    p=subprocess.run([exe,*args],input=data,env=env,capture_output=True,timeout=90)
    if success:assert p.returncode==0,(args,p.stderr.decode(errors="replace"))
    trace={int(row[1]):[int(row[2]),int(row[3])] for line in p.stderr.decode(errors="replace").splitlines()
           if (row:=line.split()) and row[0]=="FFV1_RICE"}
    return p,trace


def layout(fmt,w,h):
    # Chroma dimensions use ceil-shifts on odd sizes, just like the container.
    if fmt in ("bgr0","bgra","ya8"):
        planes=[(w,h,4 if fmt!="ya8" else 2)]
        bits=8
    elif fmt.startswith("gray"):
        planes=[(w,h,1)]
        bits=int(fmt[4:-2].removeprefix("f")) if fmt.endswith("le") else 8
    elif fmt.startswith("gbr"):
        bits=int(fmt.removeprefix("gbrap").removeprefix("gbrp")[:-2].removeprefix("f"))
        planes=[(w,h,1)]*(4 if fmt.startswith("gbrap") else 3)
    elif fmt.startswith("yuv"):
        alpha=fmt.startswith("yuva")
        yuv=fmt[4 if alpha else 3:]
        layouts={"420":(2,2),"422":(2,1),"444":(1,1)}
        sx,sy=layouts[yuv[:3]]
        bits=int(yuv[4:-2]) if yuv.endswith("le") else 8
        chroma=((w+sx-1)//sx,(h+sy-1)//sy,1)
        planes=[(w,h,1),chroma,chroma]+([(w,h,1)] if alpha else [])
    else:
        raise ValueError(fmt)
    return bits,planes


def authored(fmt,w,h,frames=6):
    bits,planes=layout(fmt,w,h)
    rng=random.Random(1281+bits+w)
    result=[]
    for f in range(frames):
        if f==1:
            result.append(result[0])
            continue
        frame=bytearray()
        for index,(pw,ph,channels) in enumerate(planes):
            mask=(1<<bits)-1
            for y in range(ph):
                for x in range(pw):
                    for c in range(channels):
                        if fmt=="bgr0" and c==3: value=0
                        elif f==2:value=0
                        elif f==3:value=mask if 3<=x<8 and y%3==1 else 0
                        elif f==4:value=rng.randrange(mask+1)
                        elif f==5:value=mask if (x//5+y//3+c+index)%2 else 0
                        else:value=((x*x*31+y*181+c*71+index*1711) ^ (x<<min(bits//2,8))) & mask
                        frame.extend(value.to_bytes((bits+7)//8,"little"))
        result.append(bytes(frame))
    return result


def full_alphabet(fmt,w,h):
    # Each plane spans the complete sample alphabet in a single remapped slice.
    bits,planes=layout(fmt,w,h)
    mask=(1<<bits)-1
    assert all(pw*ph>=mask+1 and channels==1 for pw,ph,channels in planes)
    return [b"".join(((i+ch*79+offset)&mask).to_bytes(2,"little")
                     for ch,(pw,ph,_) in enumerate(planes) for i in range(pw*ph)) for offset in (0,17)]


def packet_info(probe,movie):
    data=json.loads(subprocess.check_output([probe,"-v","error","-select_streams","v:0","-show_packets",
                    "-show_streams","-show_data","-show_entries",
                    "packet=pts,dts,duration,flags,size,data:stream=codec_name,pix_fmt,width,height,time_base,extradata,extradata_size",
                    "-of","json",movie]))
    return data["streams"][0],data["packets"]


def case(stock,checked,diag,tmp,name,fmt,level,coder,contexts,slices,workers,expect,
         remap=False,width=65,height=37,dense=False):
    src=full_alphabet(fmt,width,height) if dense else authored(fmt,width,height)
    if name=="v2-yuv":
        src=[src[i] for i in (0,4,0,4,0,4)]
    inp=b"".join(src)
    args=["-v","error","-xerror","-y","-f","rawvideo","-pix_fmt",fmt,"-s",f"{width}x{height}","-r","11",
          "-i","pipe:0","-c:v","ffv1","-pix_fmt",fmt,"-strict","experimental","-level",str(level),
          "-coder",coder,"-context",str(contexts),"-slices",str(slices),"-threads",str(workers),"-g","3"]
    if level>=3:
        args+=["-slicecrc","1"]
    if remap:
        args+=["-remap_mode","1"]
    movies={arm:tmp/(name+"-"+arm+".mkv") for arm in ("stock","checked","traced")}
    for arm,exe in (("stock",stock/"ffmpeg"),("checked",checked/"ffmpeg")):
        observed(exe,[*args,movies[arm]],inp)
    _,et=observed(diag,[*args,movies["traced"]],inp)
    stream,packets=packet_info(stock/"ffprobe",movies["stock"])
    assert stream["pix_fmt"]==fmt and stream["codec_name"]=="ffv1" and len(packets)==len(src),(name,stream)
    for arm in ("checked","traced"):
        assert (stream,packets)==packet_info(stock/"ffprobe",movies[arm]),(name,arm)
    decode=["-v","error","-xerror","-err_detect","explode","-threads",str(workers),"-i"]
    output=["-map","0:v:0","-fps_mode","passthrough","-c:v","rawvideo","-pix_fmt",fmt,"-f","rawvideo","pipe:1"]
    for input_arm in ("stock","checked"):
        for build in (stock,checked):
            p,_=observed(build/"ffmpeg",[*decode,movies[input_arm],*output])
            assert p.stdout==inp,(name,input_arm,build)
    p,dt=observed(diag,[*decode,movies["stock"],*output])
    assert p.stdout==inp,name
    enc={b:row[0] for b,row in et.items() if row[0]}
    dec={b:row[1] for b,row in dt.items() if row[1]}
    assert bool(enc)==expect and enc==dec,(name,expect,enc,dec)
    if fmt.startswith("gbr") and dense:
        assert 17 in enc and 16 in enc,enc
    return {"name":name,"format":fmt,"width":width,"height":height,"version":level,"coder":coder,"contexts":contexts,
            "slices":slices,"threads":workers,"remap_option":remap,"frames":len(src),"native_bytes_per_cross_decode":len(inp),
            "packet_bytes":sum(int(p["size"]) for p in packets),"packet_sizes":[int(p["size"]) for p in packets],
            "extradata_bytes":stream.get("extradata_size",0),"checked_symbols_per_direction_by_width":enc},movies["stock"],args,decode,output,src


def refusal(diag,cohort,expect):
    row,movie,args,decode,output,frames=cohort
    enc,tr=observed(diag,[*args,"-f","framecrc","pipe:1"],frames[0],"put",False)
    dec,dt=observed(diag,[*decode,movie,"-frames:v","1",*output],refuse="get",success=False)
    # A framecrc header describes the output stream even when no coded packet appears.
    rows=[l for l in enc.stdout.splitlines() if l.startswith(b"0,")]
    if expect:
        assert enc.returncode and not rows and sum(v[0] for v in tr.values())>0,(row,enc.stdout,enc.stderr)
        assert dec.returncode and not dec.stdout and sum(v[1] for v in dt.values())>0,(row,dec.stderr)
        assert b"FFV1 Rice symbol write refused" in enc.stderr and b"FFV1 Rice symbol read refused" in dec.stderr
    else:
        assert enc.returncode==0 and len(rows)==1 and not tr,(row,enc.stderr)
        assert dec.returncode==0 and dec.stdout==frames[0] and not dt,(row,dec.stderr)
    return {"encode_exit":enc.returncode,"decode_exit":dec.returncode,"emitted_packets":len(rows),
            "emitted_pixel_bytes":len(dec.stdout),"reject_put_calls":sum(v[0] for v in tr.values()),
            "reject_get_calls":sum(v[1] for v in dt.values())}


def version2_edge(stock,checked,tmp):
    # Keep this experimental v2 stream separate: even the stock writer/reader
    # does not reproduce all six authored images on this flat/key transition.
    w,h=65,37
    images=authored("yuv420p",w,h)
    inputs=b"".join(images)
    opts=["-v","error","-y","-f","rawvideo","-r","11","-s",f"{w}x{h}","-pix_fmt","yuv420p","-i","pipe:0",
          "-c:v","ffv1","-strict","experimental","-level","2","-slices","4","-coder","rice","-context","1",
          "-threads","1","-g","3"]
    movies={}
    for name,build in (("stock",stock),("checked",checked)):
        movies[name]=tmp/("edge-"+name+".mkv")
        observed(build/"ffmpeg",[*opts,movies[name]],inputs)
    info,packets=packet_info(stock/"ffprobe",movies["stock"])
    assert (info,packets)==packet_info(stock/"ffprobe",movies["checked"])
    result={}
    for name,build in (("stock",stock),("checked",checked)):
        result[name]=[]
        for _ in range(3):
            read,_=observed(build/"ffmpeg",["-v","error","-xerror","-err_detect","explode","-threads","1",
                "-i",movies["stock"],"-fps_mode","passthrough","-pix_fmt","yuv420p","-f","rawvideo","pipe:1"],success=False)
            n=len(images[0])
            assert len(read.stdout)%n==0
            frames=[read.stdout[i:i+n] for i in range(0,len(read.stdout),n)]
            matching=[frame==original for frame,original in zip(frames,images)]
            assert matching[:2]==[True,True]
            if name=="stock":
                assert read.returncode==0 and matching[3:]==[False,False,False]
            else:
                assert read.returncode and len(frames)==3 and b"FFV1 Rice symbol read refused" in read.stderr
            result[name].append({"exit":read.returncode,"emitted_frames":len(frames),"matches_authored_frame":matching})
    return {"format":"yuv420p","width":w,"height":h,"version":2,"context":1,"slices":4,
            "stock_and_checked_packet_bytes_equal":True,"per_packet_sizes":[int(p["size"]) for p in packets],"readers":result}


def truncated_slice(stock,checked):
    w,h=65,37
    images=authored("gray",w,h)
    frame=images[0]
    def encode(frames,gop):
        args=["-v","error","-f","rawvideo","-r","11","-s",f"{w}x{h}","-pix_fmt","gray","-i","pipe:0","-c:v","ffv1",
              "-level","3","-g",str(gop),"-slices","1","-slicecrc","0","-coder","rice","-context","0","-threads","1",
              "-write_crc32","0","-f","matroska","pipe:1"]
        return observed(stock/"ffmpeg",args,b"".join(frames))[0].stdout
    movie=encode([frame],1)
    extract=["-v","error","-i","pipe:0","-c:v","copy","-f","rawvideo","pipe:1"]
    packet=observed(stock/"ffmpeg",extract,movie)[0].stdout
    # One Matroska SimpleBlock, four header bytes and a two-byte size. The
    # Void replaces the deleted bytes without disturbing any enclosing sizes.
    def block_size(n):
        return (0x4000+n+4).to_bytes(2,"big")
    def remove(movie,packet,cut):
        start=movie.index(packet)
        assert int.from_bytes(packet[-3:],"big")==len(packet)-3
        assert movie[start-7:start-4]==b"\xa3"+block_size(len(packet))
        shortened=packet[:-3-cut]+(len(packet)-3-cut).to_bytes(3,"big")
        void=bytes([0xec,0x80+cut-2])+bytes(cut-2)
        return movie[:start-6]+block_size(len(shortened))+movie[start-4:start]+shortened+void+movie[start+len(packet):],shortened
    rows=[]
    for cut in (2,3,8,63):
        damaged,shortened=remove(movie,packet,cut)
        assert observed(stock/"ffmpeg",extract,damaged)[0].stdout==shortened
        row={"removed_entropy_bytes":cut}
        for name,build in (("stock",stock),("checked",checked)):
            args=["-v","error","-xerror","-err_detect","explode","-threads","1","-i","pipe:0","-f","rawvideo","pipe:1"]
            p,_=observed(build/"ffmpeg",args,damaged,success=False)
            if name=="stock":
                assert p.returncode==0 and len(p.stdout)==len(frame) and p.stdout!=frame
            else:
                assert p.returncode and not p.stdout and b"FFV1 Rice symbol read refused" in p.stderr
            row[name]={"exit":p.returncode,"emitted_pixel_bytes":len(p.stdout),"matches_original":p.stdout==frame}
        rows.append(row)
    source=[images[i] for i in (0,4,5)]
    triplet=encode(source,2)
    info=observed(stock/"ffprobe",["-v","error","-show_entries","packet=size,flags","-of","json","pipe:0"],triplet)[0]
    packets=json.loads(info.stdout)["packets"]
    assert [p["flags"].startswith("K") for p in packets]==[True,False,True]
    raw=observed(stock/"ffmpeg",extract,triplet)[0].stdout
    start=int(packets[0]["size"]); end=start+int(packets[1]["size"])
    damaged,middle=remove(triplet,raw[start:end],2)
    assert observed(stock/"ffmpeg",extract,damaged)[0].stdout==raw[:start]+middle+raw[end:]
    recovery={}
    for name,build in (("stock",stock),("checked",checked)):
        recovery[name]={}
        for threads in (1,2):
            p,_=observed(build/"ffmpeg",["-v","error","-threads",str(threads),"-thread_type","frame","-i","pipe:0",
                           "-fps_mode","passthrough","-f","rawvideo","pipe:1"],damaged)
            decoded=[p.stdout[i:i+len(frame)] for i in range(0,len(p.stdout),len(frame))]
            assert all(len(x)==len(frame) for x in decoded)
            identity=[next((i for i,original in enumerate(source) if x==original),None) for x in decoded]
            assert identity==([0,None,2] if name=="stock" else [0,2]),(name,threads,identity)
            if name=="checked": assert b"FFV1 Rice symbol read refused" in p.stderr
            recovery[name][threads]={"exit":p.returncode,"authored_frame_ordinals":identity}
    return {"format":"gray","native_frame_bytes":len(frame),"original_packet_bytes":len(packet),
            "original_entropy_and_header_bytes":len(packet)-3,"slice_crc":False,"rows":rows,
            "two_bytes_removed_from_delta_then_key":recovery}


def fate(stock,checked):
    names=("vsynth1-ffv1","vsynth1-ffv1-v0","vsynth1-ffv1-v2","vsynth1-ffv1-v3-yuv420p","vsynth1-ffv1-v3-yuv422p10",
           "vsynth1-ffv1-v3-bgr0","vsynth1-ffv1-2pass")
    out={}
    for mode,build in (("stock",stock),("checked",checked)):
        subprocess.run(["make","-j2","KEEP_FILES=1",*["fate-"+n for n in names]],cwd=build,check=True)
        out[mode]={}
        for n in names:
            receipt=(build/"tests/data/fate"/(n+".rep")).read_text().strip()
            assert receipt.startswith(n+":0:"),receipt
            out[mode][n]=receipt
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=OUT/"stock")
    p.add_argument("--checked",type=Path,default=OUT/"vive")
    p.add_argument("--fate",action="store_true")
    p.add_argument("--report",type=Path)
    args=p.parse_args()
    stock,checked=args.stock.resolve(),args.checked.resolve()
    with tempfile.TemporaryDirectory() as name:
        tmp=Path(name)
        diag=diagnostic(checked,tmp)
        # Pin the remap option to exercise wide Rice. With the ordinary
        # configuration this FFmpeg forces the range coder on high-depth data.
        profiles=[
            ("v0-gray","gray",0,"rice",0,1,1,True),
            ("v2-yuv","yuv420p",2,"rice",1,4,1,True),
            ("v3-yuva","yuva420p",3,"rice",0,4,2,True),
            ("v3-ya","ya8",3,"rice",1,4,1,True),
            ("v3-bgr0","bgr0",3,"rice",0,4,2,True),
            ("v3-bgra","bgra",3,"rice",1,4,1,True),
            ("v4-gray10","gray10le",4,"rice",0,1,1,True,True,32,32,True),
            ("v4-yuv12","yuv422p12le",4,"rice",1,1,1,True,True,128,64,True),
            ("v4-yuv16","yuv444p16le",4,"rice",0,1,1,True,True,256,256,True),
            ("v4-grayf16","grayf16le",4,"rice",1,1,1,True,True,256,256,True),
            ("v4-gbrpf16","gbrpf16le",4,"rice",0,1,1,True,True,256,256,True),
            ("v3-high-fallback","yuv422p10le",3,"rice",1,4,1,False),
            ("v4-high-fallback","yuv444p12le",4,"rice",0,4,1,False),
            ("range-default","gray",3,"range_def",0,4,1,False),
            ("range-custom","bgra",3,"range_tab",1,4,2,False),
        ]
        cases={}
        for spec in profiles:
            cases[spec[0]]=case(stock,checked,diag,tmp,*spec)
        refs={name:refusal(diag,cases[name],name.startswith(("v3-yuva","v4-gray10")))
              for name in ("v3-yuva","v4-gray10","v3-high-fallback","range-default","range-custom")}
        imports={}
        for mode,build in (("stock",stock),("checked",checked)):
            imports[mode]={}
            for unit,suffix in (("ffv1enc","put"),("ffv1dec","get")):
                data=subprocess.check_output(["nm","-u",build/"libavcodec"/(unit+".o")],text=True)
                symbols=[s for ln in data.splitlines() if ln.split() and (s:=ln.split()[-1].lstrip("_")).startswith("vive_ffv1_")]
                assert symbols==(["vive_ffv1_rice_"+suffix] if mode=="checked" else []),(mode,unit,symbols)
                imports[mode][unit]=symbols
        result={"ffmpeg":PIN,"imports":imports,"profiles":[v[0] for v in cases.values()],"forced_refusal":refs,
                "experimental_v2_flat_transition":version2_edge(stock,checked,tmp),
                "truncated_v3_slice":truncated_slice(stock,checked)}
        if args.fate:result["fate"]=fate(stock,checked)
    data=json.dumps(result,indent=2)+"\n"
    if args.report:args.report.write_text(data)
    else:print(data,end="")


if __name__=="__main__":
    main()
