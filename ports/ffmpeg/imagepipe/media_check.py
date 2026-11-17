"""Compare original FFprobe packets, FFmpeg pixels and upstream FATE recipes."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from imagepipe.build import PIPES

FATE = ("dds-argb dds-dxt1 dpx-probe exr-rgb-scanline-none-negative-red pictor sgi-gray16-rle "
        "sunraster-1bit-raw webp-rgb-lossless bmp-15bit bmpparser jpeg2000dec-p0_01 jpegls-2bpc "
        "jpg-rgb-1 png-gray16 pngparser psd-gray16 tiff-fax-g3 xbm11").split()
ROUTES = (("file", False, False, True, 1), ("stdin", True, False, True, 1),
          ("framed-file", False, True, True, 1), ("framed-stdin", True, True, True, 1),
          ("two-framed-stdin", True, True, True, 2), ("auto-file", False, False, False, 1),
          ("auto-stdin", True, False, False, 1))
PACKET_FIELDS = "format=format_name,probe_score:stream=codec_name,width,height,pix_fmt,time_base,avg_frame_rate:packet=pts,dts,duration,size,flags,pos,data"


def paired(products, program, argv, data):
    results = [subprocess.run([product / program, *argv], input=data, capture_output=True) for product in products]
    for result in results:
        assert b"Sanitizer" not in result.stderr and b"runtime error:" not in result.stderr, result.stderr[-600:]
    stock, vive = results
    assert (stock.returncode,stock.stdout) == (vive.returncode,vive.stdout), (program,argv,stock.returncode,vive.returncode,len(stock.stdout),len(vive.stdout))
    return stock


def unpack(packet):
    return b"".join(bytes.fromhex(row.partition(":")[2].strip().split("  ")[0])
                    for row in packet["data"].splitlines() if ":" in row)


def images(products, fixtures):
    rows=[]
    for name in PIPES:
        for path in sorted((fixtures / name).iterdir()):
            source=path.read_bytes()
            for route,pipe,framed,forced,copies in ROUTES:
                data=source*copies if pipe else None
                filename="pipe:0" if pipe else str(path)
                opts=(["-f",name+"_pipe"] if forced else []) + (["-frame_size",str(len(source))] if framed else [])
                probe=paired(products,"ffprobe",["-v","error",*opts,"-i",filename,"-show_entries",PACKET_FIELDS,
                          "-show_packets","-show_data","-of","json"],data)
                packets=json.loads(probe.stdout or b"{}").get("packets",[])
                pixels=paired(products,"ffmpeg",["-nostdin","-v","error","-threads","1",*opts,"-i",filename,"-map","0:v:0",
                          "-threads","1","-c:v","rawvideo","-f","rawvideo","pipe:1"],data)
                if forced and framed:
                    retained=paired(products,"ffprobe",["-v","error","-fflags","+noparse+nofillin",*opts,"-i",filename,
                               "-show_packets","-show_data","-of","json"],data)
                    raw=json.loads(retained.stdout)["packets"]
                    assert [unpack(packet) for packet in raw]==[source]*copies,(name,route)
                rows.append(dict(format=name,fixture=path.name,route=route,probe_status=probe.returncode,
                           decode_status=pixels.returncode,packets=len(packets),packet_bytes=sum(int(p['size']) for p in packets),
                           pixels=len(pixels.stdout),independent_framed_bytes=len(source)*copies if forced and framed else 0))
    for name in PIPES:
        byname=[r for r in rows if r["format"]==name and r["route"]=="framed-stdin"]
        assert byname and all(r["packets"]>0 and r["probe_status"]==0 for r in byname),name
        if name not in ("jpegxs","svg"):
            assert all(r["decode_status"]==0 and r["pixels"]>0 for r in byname),name
    return rows


def fate(products,samples,work):
    rows=[]
    for product in products:
        dest=work/product.name
        (dest/"tests/data/fate").mkdir(parents=True,exist_ok=True)
        args=["make","-sn","SAMPLES="+str(samples),*["fate-"+k for k in FATE]]
        lines=subprocess.check_output(args,cwd=product,text=True).splitlines()
        commands=[shlex.split(line) for line in lines if "tests/fate-run.sh " in line]
        assert len(commands)==len(FATE),(product,len(commands))
        for command in commands:
            command[0]=str((product/command[0]).resolve())
            result=subprocess.run(command,cwd=dest,capture_output=True,env=os.environ|{"V":"1"})
            name=command[1];(dest/(name+".log")).write_bytes(result.stdout+result.stderr)
            receipt=(dest/"tests/data/fate"/(name[5:]+".rep")).read_text().strip()
            assert result.returncode==0 and receipt.startswith(name[5:]+":0:"),(name,receipt,result.stderr[-500:])
            rows.append(dict(arm=product.name,target=name,official=receipt))
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("stock","vive","fixtures","work"):p.add_argument("--"+n,type=Path,required=True)
    p.add_argument("--samples",type=Path)
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True);products=[a.stock.resolve(),a.vive.resolve()]
    rows=images(products,a.fixtures.resolve());(a.work/"media.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(len(rows),"original program pairs",flush=True)
    if a.samples:
        rows=fate(products,a.samples.resolve(),a.work/"fate");(a.work/"fate.json").write_text(json.dumps(rows,indent=2)+"\n")
        print(len(rows),"original FATE executions",flush=True)
