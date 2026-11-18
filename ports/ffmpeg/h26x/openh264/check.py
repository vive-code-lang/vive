"""Compare the registered OpenH264 codecs, including headers and decoder draining."""
import argparse
from pathlib import Path
import subprocess
import tempfile

# Multiple slices and an explicit NAL size select distinct modes.
OPTIONS = (
    [], ["-coder", "cavlc"], ["-coder","cabac"],
    ["-profile:v","main","-loopfilter","0","-slices","2"],
    ["-profile:v","high","-max_nal_size","900"],
    ["-rc_mode","quality","-qmin","5","-qmax","37"],
    ["-rc_mode","bitrate","-allow_skip_frames","1","-b:v","18k"],
    ["-vf","setsar=160/99:max=1000","-color_range","pc","-colorspace","bt709"],
    ["-vf","setsar=15/17","-color_trc","smpte170m","-color_primaries","smpte170m"],
)


def equal(builds, arguments, accepted=True):
    runs = []
    for d in builds:
        p = subprocess.run([d / "ffmpeg","-nostdin","-v","error","-filter_threads","1",*arguments],
                           capture_output=True)
        if p.returncode < 0 or (p.returncode == 0) != accepted:
            raise ValueError(f"{d.name}: {arguments}, status {p.returncode}, {p.stderr[:450]!r}")
        runs.append((p.returncode,p.stdout))
    (rc,a),(rc2,b) = runs
    if rc!=rc2 or a != b or (accepted and not a):
        at = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
        raise ValueError(f"{arguments}: status {rc}/{rc2}, byte {at} of {len(a)}/{len(b)}")
    return a


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    args=p.parse_args()
    builds=(args.stock,args.vive)
    sessions=frames=sent=decoded=0
    with tempfile.TemporaryDirectory() as tmp:
        src=Path(tmp)/"input.yuv"
        bits=Path(tmp)/"encoded"
        for w,h in ((144,96),(162,114)):
            size=w*h*3//2
            with src.open("wb") as out:
                for t in range(16):
                    out.write(bytes((16 + ((i%w + t*3)//12 * 11 + i//w + t) % 220) for i in range(size)))
            encode=["-f","rawvideo","-pixel_format","yuv420p","-video_size",f"{w}x{h}",
                    "-framerate","30000/1001","-i",src,"-an","-c:v","libopenh264",
                    "-threads:v","1","-b:v","260k","-g","11","-force_key_frames","0.23"]
            for opt in OPTIONS:
                for kind in ("h264", "mp4"):
                    frag=["-movflags","+frag_keyframe+empty_moov"] if kind=="mp4" else []
                    stream=equal(builds,[*encode,*opt,*frag,"-fflags","+bitexact","-flags:v","+bitexact","-f",kind,"-"])
                    bits.write_bytes(stream)
                    media=equal(builds,["-c:v","libopenh264","-threads:v","1","-i",bits,"-map","0:v:0",
                                "-fps_mode","passthrough","-threads:v","1","-pix_fmt","yuv420p","-f","rawvideo","-"])
                    if len(media)%size:
                        raise ValueError(f"partial output picture for {kind}/{opt}")
                    sessions+=1
                    frames+=len(media)//size
                    sent+=len(stream)
                    decoded+=len(media)
        equal(builds,[*encode,"-slices","2","-max_nal_size","1200","-f","h264","-"],False)
    print(f"{sessions} encodes, {sent:,} encoded bytes, {frames} decoded frames of {decoded:,} bytes and a slice-mode refusal matched")


if __name__ == "__main__":
    main()
