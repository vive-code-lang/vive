"""Compare MPEG pass planning, quantizer equations, packets and pass logs with stock."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avcodec_client import compile_unit_probe


def private_cases(stock, vive, scratch):
    unit = "libavcodec/ratecontrol.c"
    for name in ("plans", "equation"):
        exe = scratch / name
        compile_unit_probe(vive, unit, HERE / (name + "_check.c"), exe, source=stock / "src" / unit)
        subprocess.run([exe], check=True)


def public_media(stock, vive, scratch):
    source = scratch / "sample.yuv"
    frames, width, height = 36, 112, 80
    plane = width * height
    with source.open("wb") as f:
        for n in range(frames):
            row = bytes((13 * ((i + n*3) // 16) + (i//width + 7*n//12) * 3 + (i*n//103)) & 255
                        for i in range(plane*3//2))
            f.write(row)
    variants = [
        ("mpeg1video", "mpeg1video", ["-bf","1"]),
        ("mpeg2video", "mpeg2video", ["-bf","2","-qblur","0.81"]),
        ("mpeg4", "m4v", ["-bf","2","-qcomp","0.74"]),
        ("mpeg4", "m4v", ["-rc_eq","tex^qComp","-i_qfactor","-0.73","-b_qfactor","1.22"]),
        ("mpeg2video", "mpeg2video", ["-bufsize","1200k","-maxrate","800k"]),
        ("mpeg4", "m4v", ["-lumi_mask","0.14","-dark_mask","0.19","-tcplx_mask","0.07"]),
        ("mpeg4", "m4v", ["-mpv_flags","+naq","-p_mask","0.3","-border_mask","0.12"]),
        ("mpeg2video", "mpeg2video", ["-scplx_mask","0.11"]),
    ]
    size = streams = 0
    for i,(codec,fmt,flags) in enumerate(variants):
        for phase in (0,1,2):
            runs = []
            for product in (stock,vive):
                prefix = scratch / ("pass-" + product.name)
                cmd = [product / "ffmpeg","-hide_banner","-loglevel","error","-nostdin",
                       "-f","rawvideo","-video_size",f"{width}x{height}","-framerate","25",
                       "-pixel_format","yuv420p","-i",source,"-c:v",codec,"-g","12","-b:v","390k",
                       "-threads","1","-flags","+bitexact", *flags]
                if phase:
                    cmd += ["-pass",str(phase),"-passlogfile",prefix]
                p = subprocess.run([*cmd,"-f",fmt,"pipe:1"],capture_output=True)
                if p.returncode or not p.stdout:
                    raise ValueError(f"{codec}/{i}/{phase} exited {p.returncode} ({product.name}) {p.stderr[-360:]!r}")
                stats = prefix.with_name(prefix.name+"-0.log").read_bytes() if phase==1 else b""
                runs.append((p.stdout,stats))
            if runs[0]!=runs[1]:
                raise ValueError(f"{codec}/{i}/{phase} packet or pass log mismatch")
            streams+=1
            size += sum(map(len,runs[0]))
    print(f"{streams} streams of {frames} pictures, {size:,} identical packet and pass log bytes")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("vive",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        paths=(args.stock.resolve(),args.vive.resolve(),Path(tmp))
        private_cases(*paths)
        public_media(*paths)


if __name__=="__main__":
    main()
