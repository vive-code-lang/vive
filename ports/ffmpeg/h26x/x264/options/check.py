"""Exercise libx264's registered option handling with the same external x264 build."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avcodec_client import compile_unit_probe

W, H, N = 64, 48, 6


def video(path, fmt):
    if fmt in {"rgb24","bgr24"}:
        size, bits = 3 * W * H, 8
    else:
        scale = 3 if "444" in fmt else (2 if "422" in fmt else 1.5)
        size, bits = int(W * H * scale), 10 if "10" in fmt else 8
    with path.open("wb") as f:
        for frame in range(N):
            values = ((i*97 + frame*43 + (i//19 ^ (frame+2))*11 + (i%23)*(i%13)) & ((1<<bits)-1)
                      for i in range(size))
            f.write(array("H" if bits==10 else "B", values).tobytes())


def diagnostics(data, folder):
    # FFmpeg's filter and encoder tasks shut down concurrently. Compare each
    # task's messages in order, independent of how the two writes interleave.
    data = data.replace(str(folder).encode(), b"WORK")
    data = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ ADDRESS", data)
    data = re.sub(rb"mpp\[\d+\]", b"mpp[PID]", data)
    groups = {}
    for line in data.splitlines():
        prefix = line.partition(b"]")[0] if line.startswith(b"[") else b""
        groups.setdefault(prefix, []).append(line)
    return groups


def main(stock, checked, output):
    variants = [
        ("abr","yuv420p",["-b:v","140k","-maxrate","230k","-bufsize","400k","-rc_init_occupancy","75000",
                            "-qmin","9","-qmax","40","-qdiff","5","-i_qfactor","1.3","-b_qfactor","1.59"]),
        ("crf","yuv420p",["-crf","19.25","-crf_max","28.5","-qblur","0.2","-qcomp","0.7","-g","8","-bf","2"]),
        ("cqp","yuv420p",["-qp","22","-aq-mode","2","-aq-strength","1.3","-rc-lookahead","4"]),
        ("profile","yuv420p",["-profile:v","main","-level:v","3.1","-coder","1","-b_strategy","1",
                                "-weightp","1","-weightb","0","-aud","1","-nal-hrd","none"]),
        ("analysis","yuv422p",["-preset","medium","-tune","animation","-partitions","p8x8,i4x4",
                                "-psy-rd","0.7:0.2","-deblock","1:1","-me_range","11","-subq","4",
                                "-fast-pskip","0","-mixed-refs","1","-8x8dct","1","-trellis","1","-direct-pred","auto"]),
        ("string","yuv420p",["-x264opts","ref=2:aud:me=hex:subme=3:sar=4/3:keyint=12"]),
        ("dict","yuv420p",["-x264-params","ref=3:aud=1:no-such-x264-key=1:keyint=7"]),
        ("color","yuv444p",["-color_range","pc","-colorspace","bt709","-color_primaries","bt709",
                              "-color_trc","smpte2084","-chroma_sample_location","left","-threads","1"]),
        ("ten","yuv420p10le",["-crf","21","-profile:v","high10","-refs","2"]),
        ("rgb","rgb24",["-crf","25","-preset","fast"]),
        ("bgr","bgr24",["-qp","23","-preset","veryfast"]),
        ("bad_preset","yuv420p",["-preset","no-such-x264-preset"]),
        ("bad_profile","yuv420p",["-profile:v","no-such-h264-profile"]),
        ("bad_string","yuv420p",["-x264opts","not-an-x264-option=27"]),
        ("bad_string_value","yuv420p",["-x264opts","ref=no-integer"]),
        ("bad_direct","yuv420p",["-wpredp","not-valid"]),
        ("empty_option","yuv420p",["-x264opts","ref=2:"]),
    ]
    output.mkdir(parents=True,exist_ok=True)
    for fmt in sorted({v[1] for v in variants}):
        video(output/(fmt+".raw"),fmt)

    def compare(case):
        name,fmt,options = case
        expect_fail = name.startswith("bad_") or name == "empty_option"
        result = []
        for label,build in (("stock",stock),("checked",checked)):
            folder = output / (name+"-"+label); folder.mkdir(exist_ok=True)
            stream = folder/"out.h264"
            codec = "libx264rgb" if fmt in {"bgr24","rgb24"} else "libx264"
            args = [build/"ffmpeg","-hide_banner","-loglevel","error","-y","-f","rawvideo",
                    "-video_size",f"{W}x{H}","-pixel_format",fmt,"-framerate","24","-i",output/(fmt+".raw"),
                    "-threads","1","-c:v",codec,*options,"-f","h264",stream]
            r = subprocess.run(args,cwd=folder,capture_output=True)
            (folder/"encoder.log").write_bytes(r.stderr)
            data = stream.read_bytes() if stream.exists() else b""
            if bool(r.returncode) != expect_fail or (not expect_fail and not data):
                raise ValueError(f"{label}/{name} unexpected exit {r.returncode}: {r.stderr!r}")
            planes = b""
            if not expect_fail:
                dec = subprocess.run([build/"ffmpeg","-v","error","-threads","1","-f","h264","-i",stream,
                                      "-c:v","rawvideo","-threads:v","1","-f","rawvideo","pipe:1"],capture_output=True,check=True)
                planes = dec.stdout
            diagnostic = diagnostics(r.stderr, folder) if expect_fail else {}
            result.append((r.returncode,data,planes,diagnostic))
        if result[0] != result[1]:
            raise ValueError(f"{name}: status, encoded stream, or decoded planes differ")
        return {"case":name,"exit":result[0][0],"stream_bytes":len(result[0][1]),"frame_bytes":len(result[0][2])}

    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(compare,variants))
    def inspect(build):
        unit = "libavcodec/libx264.c"
        with tempfile.TemporaryDirectory() as work:
            exe = Path(work) / "probe"
            compile_unit_probe(build, unit, HERE / "probe.c", exe, source=stock / "src" / unit)
            return subprocess.check_output([exe])

    with ThreadPoolExecutor() as pool:
        control, candidate = pool.map(inspect, (stock, checked))
    lines = control.splitlines()
    if control != candidate or len(lines) != 96:
        raise ValueError("libx264 parameter, CPB, HDR or extradata observation differs")
    (output/"state.json").write_text(json.dumps({"cases":len(lines),"identical_bytes":len(control)},indent=2)+"\n")
    (output/"options.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(f"{len(rows)} option profiles matched, {sum(not r['exit'] for r in rows)} byte-identical encoded streams and decoded outputs; {len(lines)} full encoder states")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path);p.add_argument("checked",type=Path)
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        main(args.stock.resolve(),args.checked.resolve(),(args.out or Path(scratch)).resolve())
