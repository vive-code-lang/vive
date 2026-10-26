"""Exercise the registered row and slice stages and standalone gray FFV1 AVI."""
import argparse
from fractions import Fraction
import importlib.util
import json
import os
import platform
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("ffv1_residual_checker",HERE.parent/"check.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
spec=importlib.util.spec_from_file_location("ffv1_gray_cli",HERE/"standalone.py")
gray=importlib.util.module_from_spec(spec)
spec.loader.exec_module(gray)
from qoi_upstream_check import link_line

EXPORTS=("line_put","line_get","range_predict","range_difference","range_restore","slice_count","slice_crc","slice_tail","slice_seal")


def diagnostic(checked,tmp):
    link=checked.parent/"link";cmd=link_line(checked);cc=cmd[0];objects=[]
    for name in EXPORTS:
        obj=tmp/(name+".o")
        subprocess.run([cc,"-O3","-fPIC","-std=c11","-Dvive_ffv1_"+name+"=ffv1_actual_"+name,
                        "-c",link/("ffv1_"+name+".c"),"-o",obj],check=True)
        objects.append(obj)
    shim=tmp/"dispatch.o"
    subprocess.run([cc,"-O2","-fPIC","-std=c11","-I",HERE,"-c",HERE/"dispatch.c","-o",shim],check=True)
    exe=tmp/"trace-ffmpeg";cmd[cmd.index("ffmpeg_g")]=str(exe)
    at=cmd.index("-lvive_ffv1_rows");cmd[at:at]=list(map(str,[shim,*objects]))
    subprocess.run(cmd,cwd=checked,check=True)
    return exe


def run(exe,args,data=None,refuse=None,may_fail=False):
    env=dict(os.environ)
    if refuse:env["VIVE_FFV1_ROWS_REFUSE"]=refuse
    else:env.pop("VIVE_FFV1_ROWS_REFUSE",None)
    p=subprocess.run([exe,*args],input=data,capture_output=True,env=env,timeout=90)
    if not may_fail: assert p.returncode==0,(args,p.stderr[:550])
    reach={}
    for line in p.stderr.splitlines():
        f=line.split()
        if f and f[0]==b"FFV1_ROWS":reach.setdefault(f[1].decode(),{})[int(f[2])]=int(f[3])
    return p,reach


def profiles(stock,checked,diag,tmp):
    # These fixtures and original 15-profile selection are the residual cut.
    specs=[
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
    result={};fixtures={}
    for spec in specs:
        case=base.case(stock,checked,diag,tmp,*spec)
        row,movie,args,dec,out,frames=case
        _,enc=run(diag,[*args,"-f","framecrc","pipe:1"],b"".join(frames))
        decoded,read=run(diag,[*dec,movie,*out])
        assert decoded.stdout==b"".join(frames)
        assert bool(enc.get("put"))==spec[7] and bool(read.get("get"))==spec[7]
        assert bool(enc.get("range_predict"))!=spec[7] and enc.get("range_predict")==read.get("range_predict")
        assert enc.get("range_difference")==read.get("range_restore")
        assert enc["seal"][0]==row["slices"]*row["frames"] and read["tail"][0]==enc["seal"][0]
        if row["version"]>=3:
            assert read["crc"][0]==read["tail"][0] and read["count"][0]>0
        row["registered_encode_calls"]=enc;row["registered_decode_calls"]=read
        result[spec[0]]=row;fixtures[spec[0]]=case
    return result,fixtures


def forced(diag,fixtures):
    cases=[]
    for name,field,side,expected in [("v3-yuva","put","enc",False),("v3-yuva","get","dec",False),
            ("v3-yuva","seal","enc",False),("v3-yuva","tail","dec",False),("v3-yuva","crc","dec",False),
            ("v3-yuva","count","dec",False),("range-default","range_predict","enc",False),("range-default","range_predict","dec",False),
            ("range-default","range_difference","enc",False),("range-default","range_restore","dec",False),
            ("range-custom","put","enc",True),("range-custom","get","dec",True)]:
        _,movie,args,dec,out,frames=fixtures[name]
        if side=="enc":
            p,reach=run(diag,[*args,"-f","framecrc","pipe:1"],frames[0],field,True)
            units=sum(line.startswith(b"0,") for line in p.stdout.splitlines())
        else:
            p,reach=run(diag,[*dec,movie,"-frames:v","1",*out],refuse=field,may_fail=True)
            units=len(p.stdout)
        if expected:
            assert p.returncode==0 and field not in reach and (units==1 if side=="enc" else p.stdout==frames[0])
        else:
            assert p.returncode and not units and sum(reach.get(field,{}).values())>0,(name,field,side,p.stderr[:240],reach)
        cases.append({"profile":name,"operation":field,"direction":side,"exit":p.returncode,"output_packets_or_pixel_bytes":units,
                      "forced_calls":sum(reach.get(field,{}).values())})
    return cases


def v2(stock,baseline,checked,tmp):
    images=base.authored("yuv420p",65,37);inputs=b"".join(images)
    opts=["-v","error","-y","-f","rawvideo","-r","11","-s","65x37","-pix_fmt","yuv420p","-i","pipe:0",
          "-c:v","ffv1","-strict","experimental","-level","2","-slices","4","-coder","rice","-context","1","-threads","1","-g","3"]
    builds={"stock":stock,"rows":checked}
    if baseline:builds["residual_cut"]=baseline
    packets={};reads={}
    for name,b in builds.items():
        movie=tmp/("edge2-"+name+".mkv")
        run(b/"ffmpeg",[*opts,movie],inputs)
        packets[name]=base.packet_info(stock/"ffprobe",movie)
    assert all(v==packets["stock"] for v in packets.values())
    for name,b in builds.items():
        reads[name]=[]
        for _ in range(3):
            p,_=run(b/"ffmpeg",["-v","error","-xerror","-err_detect","explode","-threads","1","-i",tmp/"edge2-stock.mkv",
                                "-fps_mode","passthrough","-pix_fmt","yuv420p","-f","rawvideo","pipe:1"],may_fail=True)
            size=len(images[0]);assert len(p.stdout)%size==0
            output=[p.stdout[j:j+size] for j in range(0,len(p.stdout),size)]
            matches=[a==b for a,b in zip(output,images)]
            if name=="stock":
                assert p.returncode==0 and len(matches)==6 and matches[3:]==[False]*3
            elif name=="residual_cut":
                assert p.returncode and len(matches)==3 and b"FFV1 Rice symbol read refused" in p.stderr
            else:
                assert p.returncode and b"FFV1 row read refused" in p.stderr
            reads[name].append({"exit":p.returncode,"authored_pixel_match":matches})
    return {"codec_packet_sizes":[int(x["size"]) for x in packets["stock"][1]],"readers":reads}



def damaged(stock,baseline,checked):
    frames=base.authored("gray",65,37)
    images=[frames[i] for i in (0,4,5)]
    extract=["-v","error","-i","pipe:0","-c:v","copy","-f","rawvideo","pipe:1"]
    builds={"stock":stock,"rows":checked}
    if baseline:builds["residual_cut"]=baseline
    cases=[]
    for ec,version in ((0,3),(1,3),(2,4)):
        args=["-v","error","-f","rawvideo","-r","11","-s","65x37","-pix_fmt","gray","-i","pipe:0",
              "-c:v","ffv1","-strict","experimental","-level",str(version),"-g","2","-slices","1","-slicecrc",str(ec),
              "-coder","rice","-context","0","-threads","1","-write_crc32","0","-f","matroska","pipe:1"]
        movie=run(stock/"ffmpeg",args,b"".join(images))[0].stdout
        info=json.loads(run(stock/"ffprobe",["-v","error","-show_entries","packet=size,flags","-of","json","pipe:0"],movie)[0].stdout)
        sizes=[int(p["size"]) for p in info["packets"]]
        assert [p["flags"].startswith("K") for p in info["packets"]]==[True,False,True]
        payload=run(stock/"ffmpeg",extract,movie)[0].stdout
        mid=payload[sizes[0]:sum(sizes[:2])];p=movie.index(mid)
        for fault in (("remove_two","size_overflow") if not ec else ("crc","status")):
            if fault=="remove_two":
                n=len(mid)-5
                changed=mid[:n]+n.to_bytes(3,"big")
                # Keep the Matroska Block, Cluster and enclosing Segment valid.
                assert movie[p-7:p-4]==bytes([0xa3])+(0x4000+len(mid)+4).to_bytes(2,"big")
                damaged=(movie[:p-6]+(0x4000+len(changed)+4).to_bytes(2,"big")+movie[p-4:p]+changed+
                         bytes([0xec,0x80])+movie[p+len(mid):])
            else:
                changed=bytearray(mid)
                if fault=="size_overflow":changed[-3:]=bytes([255,254,250])
                else:changed[-1 if fault=="crc" else -5]^=0x23
                damaged=movie[:p]+changed+movie[p+len(mid):]
            assert run(stock/"ffmpeg",extract,damaged)[0].stdout==payload[:sizes[0]]+changed+payload[sum(sizes[:2]):]
            row={"version":version,"error_detection":ec,"fault":fault,"readers":{}}
            for name,b in builds.items():
                row["readers"][name]={}
                if fault in ("crc","status"):expected=[0,0,2]
                elif fault=="remove_two" and name=="stock":expected=[0,None,2]
                else:expected=[0,2]
                for t in (1,2):
                    r,_=run(b/"ffmpeg",["-v","error","-threads",str(t),"-thread_type","frame","-i","pipe:0",
                                         "-fps_mode","passthrough","-f","rawvideo","pipe:1"],damaged)
                    length=len(images[0]);assert len(r.stdout)%length==0
                    indexes=[next((i for i,img in enumerate(images) if img==r.stdout[j:j+length]),None)
                             for j in range(0,len(r.stdout),length)]
                    assert indexes==expected,(fault,name,t,indexes)
                    logged=b"CRC mismatch" in r.stderr
                    assert logged==(fault in ("crc","status"))
                    row["readers"][name][t]={"exit":r.returncode,"authored_frame_ordinals":indexes,"crc_mismatch":logged}
            cases.append(row)
    return cases


def standalone(stock,checked,library,tmp):
    rows=[];added=0
    enc=[sys.executable,HERE/"standalone.py","--library",library,"encode"]
    dec=[sys.executable,HERE/"standalone.py","--library",library,"decode"]
    for w,h in ((1,1),(5,7),(65,37),(128,64),(257,19)):
        for gop in (1,3,12):
            args=["-v","error","-xerror","-y","-f","rawvideo","-s",f"{w}x{h}","-pix_fmt","gray","-r","30000/1001",
                  "-i","pipe:0","-c:v","ffv1","-pix_fmt","gray","-strict","experimental","-level","0","-coder","rice",
                  "-context","0","-slices","1","-threads","1","-g",str(gop)]
            images=base.authored("gray",w,h);raw=b"".join(images)
            a,b=tmp/"stock.avi",tmp/"standalone.avi"
            run(stock/"ffmpeg",[*args,a],raw)
            standalone=subprocess.run([*enc,"--width",str(w),"--height",str(h),"--rate","30000/1001","--gop",str(gop)],
                                      input=raw,capture_output=True,check=True).stdout
            b.write_bytes(standalone)
            sa,pa=base.packet_info(stock/"ffprobe",a);sb,pb=base.packet_info(stock/"ffprobe",b)
            for k in ("codec_name","pix_fmt","width","height","time_base"):assert sa[k]==sb[k],(k,sa,sb)
            assert pa==pb and len(pa)==len(images)
            for f in (a,b):
                for ff in (stock,checked):
                    p,_=run(ff/"ffmpeg",["-v","error","-xerror","-i",f,"-fps_mode","passthrough","-pix_fmt","gray",
                                         "-f","rawvideo","pipe:1"])
                    assert p.stdout==raw
                own=subprocess.run(dec,input=f.read_bytes(),check=True,capture_output=True)
                assert own.stdout==raw
            x,y,packets=gray.parse_avi(standalone)
            if gop==3:
                bad=[(packets[1:],"initial_delta"),([bytes([0xe1])+packets[0][1:]],"other_header"),
                     ([packets[0][:-1]],"short_key")]
                for badpk,kind in bad:
                    out=subprocess.run(dec,input=gray.avi(x,y,Fraction(30000,1001),badpk),capture_output=True)
                    assert out.returncode and not out.stdout,(kind,w,h,out.stderr)
                    added+=1
            rows.append({"width":w,"height":h,"frames":len(images),"gop":gop,"time_base":sa["time_base"],
                         "packet_bytes":sum(len(p) for p in packets),"bytes_per_decoded_stream":len(raw)})
    return {"cross_decodes_per_sequence":6,"profiles":rows,"refused_corrupt_or_unsupported_avis":added}


def standalone_linkage(library):
    if platform.system()=="Darwin":
        lines=subprocess.check_output(["otool","-L",library],text=True).splitlines()[1:]
        declared=[line.strip().split(" (compatibility version",1)[0] for line in lines]
        needed=[item for item in declared if Path(item).name!=library.name]
        method="otool -L"
    else:
        headers=subprocess.check_output(["readelf","-d",library],text=True)
        needed=re.findall(r"\(NEEDED\).*?\[(.*?)\]",headers)
        method="readelf -d"
    symbols=subprocess.check_output(["nm","-u",library],text=True)
    undefined=[line.split()[-1] for line in symbols.splitlines() if line.strip()]
    assert not any("libav" in item or "libsw" in item for item in needed)
    assert not any(s.lstrip("_").startswith(("av_","avcodec_","avformat_","ff_")) for s in undefined)
    return {"dependency_command":method,"shared_libraries":needed,"undefined_symbols":undefined}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=base.CACHE/"ffv1-rows-builtin/stock")
    p.add_argument("--checked",type=Path,default=base.CACHE/"ffv1-rows-builtin/vive")
    p.add_argument("--residual-baseline",type=Path)
    p.add_argument("--fate",action="store_true");p.add_argument("--report",type=Path)
    args=p.parse_args();stock=args.stock.resolve();checked=args.checked.resolve()
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);diag=diagnostic(checked,tmp)
        cohorts,fixtures=profiles(stock,checked,diag,tmp)
        result={"ffmpeg":base.PIN,"profiles":list(cohorts.values()),"forced_refusals":forced(diag,fixtures),
                "experimental_v2":v2(stock,args.residual_baseline,checked,tmp),
                "damaged_delta_cases":damaged(stock,args.residual_baseline,checked),
                "standalone":standalone(stock,checked,checked.parent/"link/ffv1gray.so",tmp)}
        result["standalone"]["linkage"]=standalone_linkage(checked.parent/"link/ffv1gray.so")
        result["imports"]={}
        for label,build in (("stock",stock),("rows",checked)):
            result["imports"][label]={}
            for unit in ("ffv1enc","ffv1dec"):
                raw=subprocess.check_output(["nm","-u",build/"libavcodec"/(unit+".o")],text=True)
                found=sorted(word for line in raw.splitlines() if line.split()
                             and (word:=line.split()[-1].lstrip("_")).startswith("vive_ffv1_"))
                wanted={"ffv1enc":{"vive_ffv1_line_put","vive_ffv1_range_predict","vive_ffv1_range_difference","vive_ffv1_slice_seal"},
                        "ffv1dec":{"vive_ffv1_line_get","vive_ffv1_range_predict","vive_ffv1_range_restore","vive_ffv1_slice_count","vive_ffv1_slice_crc","vive_ffv1_slice_tail"}}
                if label=="rows":assert wanted[unit].issubset(found),(unit,found)
                else:assert not found,(unit,found)
                result["imports"][label][unit]=found
        if args.fate:result["fate"]=base.fate(stock,checked)
    body=json.dumps(result,indent=2)+"\n"
    if args.report:args.report.write_text(body)
    else:print(body,end="")


if __name__=="__main__":main()
