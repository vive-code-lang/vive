"""Compare registered Motion JPEG filters on original files, pipes, and QuickTime remuxes."""
import argparse
import json
from pathlib import Path
import subprocess


def run(cmd, data=None):
    return subprocess.run(cmd, input=data, capture_output=True, timeout=90)


def observation(build, film, transport, work, filter_name):
    path = film if transport == "file" else "pipe:0"
    incoming = None if transport == "file" else film.read_bytes()
    input_options = ["-f", "image2pipe", "-c:v", "mjpeg"] if transport == "image2pipe" else []
    prefix = [build / "ffmpeg", "-y", "-nostdin", "-v", "error", "-fflags", "+bitexact",
              *input_options, "-i", path, "-map", "0:v:0", "-c:v", "copy"]
    raw = run([*prefix, "-bsf:v", filter_name, "-f", "mjpeg", "pipe:1"], incoming)
    repeated = run([*prefix, "-bsf:v", filter_name + "," + filter_name, "-f", "mjpeg", "pipe:1"], incoming)
    assert raw.returncode == repeated.returncode, (film, transport)
    if raw.stdout:
        if filter_name == "mjpegadump":
            assert raw.stdout == repeated.stdout, (film, transport)
        else:
            assert len(repeated.stdout) > len(raw.stdout), (film, transport)
    output = work / (film.name + "-" + transport + ".mov")
    tag = "mjpa" if filter_name == "mjpegadump" else "jpeg"
    mov = run([*prefix, "-bsf:v", filter_name, "-tag:v", tag, "-map_metadata", "-1",
               "-fflags", "+bitexact", "-f", "mov", output], incoming)
    container = output.read_bytes() if output.exists() else b""
    if not container:
        return raw.returncode, raw.stdout, mov.returncode, b"", None, [], None, b"", repeated.stdout
    probe = run([build / "ffprobe", "-v", "error", "-show_packets", "-select_streams", "v:0",
                 "-show_entries", "packet=pts,dts,duration,size,pos,flags", "-of", "json", output])
    packets = json.loads(probe.stdout).get("packets", [])
    decode = run([build / "ffmpeg", "-v", "error", "-threads", "1", "-flags", "+bitexact",
                  "-idct", "simple", "-i", output, "-map", "0:v:0", "-fps_mode", "passthrough",
                  "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"])
    return raw.returncode, raw.stdout, mov.returncode, container, probe.returncode, packets, decode.returncode, decode.stdout, repeated.stdout


def grade(stock, vive, movies, work, filter_name="mjpegadump"):
    results = []
    for arm in ("stock","vive"):
        (work / arm).mkdir(parents=True, exist_ok=True)
    for movie in movies:
        transports = ("file", "pipe", "image2pipe") if movie.suffix.lower() == ".jpg" else ("file", "pipe")
        for transport in transports:
            a = observation(stock, movie, transport, work / "stock", filter_name)
            b = observation(vive, movie, transport, work / "vive", filter_name)
            assert a == b, (movie, transport)
            raw_status, raw, mux_status, mov, probe_status, packets, decode_status, pixels, repeated = a
            if movie.name == "mjpeg_field_order.avi":
                assert raw and mov and len(packets) == 3 and pixels
                assert raw_status == mux_status == probe_status == decode_status == 0
            results.append(dict(source=movie.name, transport=transport, input_bytes=movie.stat().st_size,
                                raw_status=raw_status, raw_bytes=len(raw), mux_status=mux_status,
                                mov_bytes=len(mov), probe_status=probe_status, packets=len(packets),
                                decode_status=decode_status, decoded_bytes=len(pixels), twice_bytes=len(repeated)))
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","work","report"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    p.add_argument("--filter", choices=("mjpegadump","mjpeg2jpeg"), default="mjpegadump")
    a=p.parse_args()
    result = grade(a.stock.resolve(), a.vive.resolve(), [f.resolve() for f in a.files], a.work.resolve(), a.filter)
    a.report.write_text(json.dumps(result, indent=2)+"\n")
    print(len(result), sum(r["packets"] for r in result), sum(r["raw_bytes"] for r in result),
          sum(r["mov_bytes"] for r in result), sum(r["decoded_bytes"] for r in result))
