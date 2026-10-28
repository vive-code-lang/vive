"""Decode authentic JPEG XS and SVG packets produced by both original FFprobe programs."""
import argparse
import json
from pathlib import Path
import subprocess
from media_check import unpack


def check(stock, vive, fixtures, out, jpegxs, ffmpeg):
    out.mkdir(parents=True,exist_ok=True)
    results={}
    for name in ("jpegxs","svg"):
        original=next((fixtures/name).iterdir())
        data=original.read_bytes()
        def decode(path,label):
            destination=out/(name+"-"+label+".raw")
            if name=="jpegxs":
                args=[jpegxs,"-i",path,"-o",destination,"--lp","1"]
            else:
                args=[ffmpeg,"-nostdin","-v","error","-threads","1","-f",name+"_pipe","-i",path,
                      "-frames:v","1","-threads","1","-f","rawvideo","-y",destination]
            subprocess.run(args,capture_output=True,check=True)
            pixels=destination.read_bytes();assert pixels
            return pixels
        expected=decode(original,"reference")
        for arm in (stock,vive):
            record=subprocess.run([arm/"ffprobe","-v","error","-f",name+"_pipe","-fflags","+noparse+nofillin",
                "-frame_size",str(len(data)),"-i","pipe:0","-show_packets","-show_data","-of","json"],
                input=data,capture_output=True,check=True)
            assert b"Sanitizer" not in record.stderr and b"runtime error:" not in record.stderr
            packet=b"".join(unpack(p) for p in json.loads(record.stdout)["packets"])
            assert packet==data
            path=out/(name+"-"+arm.name+".packet");path.write_bytes(packet)
            assert decode(path,arm.name)==expected
        results[name]=dict(packet_bytes=len(data),decoded_bytes=len(expected))
    (out/"result.json").write_text(json.dumps(results,indent=2)+"\n")
    print(results)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","fixtures","out","jpegxs","ffmpeg"):
        p.add_argument("--"+name,type=Path,required=True)
    a=p.parse_args()
    check(*(getattr(a,k).resolve() for k in ("stock","vive","fixtures","out","jpegxs","ffmpeg")))
