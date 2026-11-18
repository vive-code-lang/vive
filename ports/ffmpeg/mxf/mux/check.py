"""Compare complete MXF, D-10 and OP-Atom files from two registered FFmpeg builds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import tempfile


def cases(samples):
    mxf = samples / "mxf"
    sony = ["-i", mxf / "Sony-00001.mxf"]
    avid = ["-i", mxf / "Avid-00005.mxf"]
    hdr = ["-i", mxf / "Meridian-Apple_ProResProxy-HDR10.mxf"]
    xdcam = ["-i", mxf / "omneon_8.3.0.0_xdcam_startc_footer.mxf"]
    gop = ["-f", "lavfi", "-i", "testsrc2=size=96x64:rate=25", "-frames:v", "286",
           "-c:v", "mpeg2video", "-g", "17", "-bf", "2", "-b:v", "180k", "-threads", "1"]
    d10 = [*avid, "-map", "0:v:0", "-map", "0:a:0", "-c:v", "mpeg2video", "-b:v", "30000k",
           "-minrate:v", "30000k", "-maxrate:v", "30000k", "-bufsize:v", "30000k",
           "-rc_init_occupancy", "30000k", "-vf", "scale=w=1280:h=720", "-threads:v", "1"]
    return [
        ("variable GOP", "mxf", gop, True),
        ("lossless 4:4:4 12-bit portrait", "mxf",
         ["-f", "lavfi", "-i", "testsrc2=size=128x256:rate=24", "-frames:v", "9", "-vf", "format=yuv444p12le",
          "-c:v", "ffv1", "-level", "3", "-slices", "4", "-threads:v", "1"], True),
        ("lossless upper-field RGBA", "mxf",
         ["-f", "lavfi", "-i", "testsrc=size=128x72:rate=25", "-frames:v", "7", "-vf", "format=bgra,setfield=tff",
          "-c:v", "ffv1", "-level", "3", "-threads:v", "1", "-metadata", "file_package_name=🎞"], True),
        ("D-10 eight-channel 16-bit", "mxf_d10", [*d10, "-c:a", "pcm_s16le", "-ac", "8"], True),
        ("D-10 two-channel 24-bit", "mxf_d10", [*d10, "-c:a", "pcm_s24le", "-ac", "2"], True),
        ("DV with two audio tracks", "mxf", [*avid, "-map", "0", "-c", "copy", "-metadata", "reel_name=Vive"], True),
        ("HDR ProRes comments", "mxf", [*hdr, "-map", "0", "-c", "copy", "-metadata", "comment_note=étude"], True),
        ("XDCAM audio slices", "mxf", [*xdcam, "-map", "0:v", "-map", "0:a", "-c", "copy"], True),
        ("OP-Atom video", "mxf_opatom", [*sony, "-map", "0:v", "-c", "copy"], True),
        ("OP-Atom single-channel PCM", "mxf_opatom", [*avid, "-map", "0:a:0", "-c", "copy"], True),
        ("OP-Atom rejects multiple tracks", "mxf_opatom", [*avid, "-map", "0", "-c", "copy"], False),
    ]


def compare(exes, case, pipe):
    label, fmt, options, valid = case
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "out.mxf"
        rows = []
        for exe in exes:
            path.unlink(missing_ok=True)
            command = [exe, "-nostdin", "-loglevel", "error", "-y", *options, "-fflags", "+bitexact",
                       "-flags", "+bitexact", "-f", fmt, "pipe:1" if pipe else path]
            result = subprocess.run(command, capture_output=True)
            payload = result.stdout if pipe else (path.read_bytes() if path.exists() else b"")
            rows.append((result.returncode, payload))
            if valid is not None and (result.returncode == 0) != valid:
                raise ValueError(f"{label} {exe} returned {result.returncode}\n{result.stderr[-1000:]!r}")
        if rows[0] != rows[1] or (rows[0][0] == 0 and not rows[0][1]):
            raise ValueError(f"{label} ({'pipe' if pipe else 'file'}) differs: {[(rc,len(data)) for rc,data in rows]}")
    return rows[0][0], len(rows[0][1])


def held_out_cases(stock, paths):
    for path in paths:
        probe = [stock.with_name("ffprobe"), "-loglevel", "quiet", "-show_entries",
                 "stream=codec_type,codec_name", "-of", "json", path]
        streams = json.loads(subprocess.check_output(probe))["streams"]
        video = next((s for s in streams if s["codec_type"] == "video"), None)
        primary = "0:v:0" if video else "0:a:0"
        yield str(path) + " native edit units", "mxf", ["-i", path, "-map", primary, "-c", "copy"], None
        yield str(path) + " clip wrapping", "mxf_opatom", ["-i", path, "-map", primary, "-c", "copy"], None



def check(stock, candidate, samples, extra=()):
    jobs = [(test, pipe) for test in [*cases(samples), *held_out_cases(stock, extra)] for pipe in (False, True)]
    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(lambda job: compare((stock, candidate), *job), jobs))
    success = sum(rc == 0 for rc, _ in rows)
    print(f"{success} complete files/pipes and {len(rows) - success} refusals matched FFmpeg ({sum(n for _, n in rows)} bytes)")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("samples", type=Path)
    p.add_argument("--held-out", nargs="*", type=Path, default=[])
    a=p.parse_args()
    check(a.stock.resolve(), a.candidate.resolve(), a.samples.resolve(), a.held_out)
