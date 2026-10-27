"""Compare actual MJPEG decoding, frame properties and seek behavior on original media."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def run(argv, data):
    p=subprocess.run(argv, input=data, capture_output=True, timeout=120)
    return p.returncode, p.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+",b" @ context",p.stderr)


def worker_logs(stderr):
    # Filter and encoder teardown messages can arrive in either order when
    # a nonseekable late-index MOV ends before its first video packet.
    lines = stderr.splitlines(keepends=True)
    prefixes = (b"[vf#", b"[vost#")
    return ([s for s in lines if not s.startswith(prefixes)],
            *([s for s in lines if s.startswith(p)] for p in prefixes))


def grade(stock, vive, sources):
    results=[]
    for source in sources:
        routes=("file","pipe","image2pipe") if source.suffix.lower()==".jpg" else ("file","pipe")
        for route in routes:
            data=None if route=="file" else source.read_bytes()
            name=source if route=="file" else "pipe:0"
            select=["-f","image2pipe","-c:v","mjpeg"] if route=="image2pipe" else []
            for seek in ([None,"0.2"] if route=="file" and source.suffix.lower()!=".jpg" else [None]):
                cases=[]
                for product in (stock,vive):
                    probe=run([product/"ffprobe","-v","error",*(select[:2] if select else []),
                               "-select_streams","v:0","-show_frames","-show_entries",
                               "frame=pts,pkt_dts,duration,width,height,pix_fmt,key_frame,pict_type,color_range",
                               "-of","json",name],data)
                    pixels=run([product/"ffmpeg","-nostdin","-v","error","-threads","1","-flags","+bitexact",
                                "-idct","simple",*select,*(["-ss",seek] if seek else []),"-i",name,
                                "-map","0:v:0","-fps_mode","passthrough","-threads","1","-c:v","rawvideo",
                                "-f","rawvideo","pipe:1"],data)
                    cases.append((probe,pixels))
                same_order = cases[0][1][2] == cases[1][1][2]
                late_index = source.name == "mjpegb_part.mov" and route == "pipe"
                if late_index:
                    assert cases[0][0] == cases[1][0] and cases[0][1][:2] == cases[1][1][:2]
                    assert worker_logs(cases[0][1][2]) == worker_logs(cases[1][1][2])
                else:
                    assert cases[0] == cases[1], (source,route,seek)
                (pr,frames,_),(rc,raw,_)=cases[0]
                frame_rows=json.loads(frames or b"{}").get("frames",[])
                if source.name=="mjpeg_field_order.avi" and route=="file" and seek is None:
                    assert len(frame_rows)==3 and rc==pr==0 and raw
                results.append(dict(file=source.name,route=route,seek=seek,probe_status=pr,
                                    frames=len(frame_rows),decode_status=rc,decoded_bytes=len(raw)))
                if late_index:
                    results[-1]["identical_stderr_order"] = same_order
    return results


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","report"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--files",type=Path,nargs="+",required=True)
    a=p.parse_args()
    rows=grade(a.stock.resolve(),a.vive.resolve(),a.files)
    a.report.write_text(json.dumps(rows,indent=2)+"\n")
    print(len(rows),sum(r["frames"] for r in rows),sum(r["decoded_bytes"] for r in rows))
