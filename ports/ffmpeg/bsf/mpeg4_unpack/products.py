"""Exercise packed MPEG-4 remuxing on original AVI, MOV and elementary streams."""
import argparse
import json
from pathlib import Path
import subprocess


def run(cmd, data=None):
    return subprocess.run(cmd, input=data, capture_output=True, timeout=90)


def grade(builds, sources, work):
    rows = []
    for source in sources:
        source = source.resolve()
        for transport in ("file", "pipe"):
            observations = []
            for name, build in builds.items():
                directory = work / name
                directory.mkdir(parents=True, exist_ok=True)
                container = directory / (source.name + "-" + transport + ".avi")
                data = source.read_bytes() if transport == "pipe" else None
                input_name = "pipe:0" if data is not None else source
                fmt = ["-f", "m4v"] if source.suffix.lower() in (".h263", ".m4v") else []
                cmd = [build / "ffmpeg", "-y", "-v", "error", "-flags", "+bitexact", "-fflags", "+bitexact",
                       *fmt, "-i", input_name, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "mpeg4_unpack_bframes",
                       "-fflags", "+bitexact", "-map_metadata", "-1", "-f", "avi", container]
                mux = run(cmd, data)
                avi = container.read_bytes() if container.exists() else b""
                if not avi:
                    observations.append((mux.returncode, avi, None, [], None, b""))
                    continue
                probe = run([build / "ffprobe", "-v", "error", "-select_streams", "v:0", "-show_packets",
                             "-show_entries", "packet=pts,dts,duration,size,flags,pos", "-of", "json", container])
                packets = json.loads(probe.stdout)["packets"]
                decode = run([build / "ffmpeg", "-v", "error", "-threads", "1", "-flags", "+bitexact",
                              "-idct", "simple", "-i", container, "-map", "0:v:0", "-fps_mode", "passthrough",
                              "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"])
                observations.append((mux.returncode, avi, probe.returncode, packets, decode.returncode, decode.stdout))
            assert all(obs == observations[0] for obs in observations[1:]), (source, transport)
            rc, avi, probe_rc, packets, decode_rc, pixels = observations[0]
            if source.name == "packed_bframes.avi":
                assert rc == decode_rc == 0 and packets and pixels
            rows.append(dict(source=source.name, transport=transport, input_bytes=source.stat().st_size,
                             mux_status=rc, container_bytes=len(avi), probe_status=probe_rc, packets=len(packets),
                             decoder_status=decode_rc, decoded_bytes=len(pixels)))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    a = p.parse_args()
    rows = grade({"stock": a.stock.resolve(), "vive": a.vive.resolve()}, a.files, a.work)
    a.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(len(rows), sum(row["packets"] for row in rows), sum(row["container_bytes"] for row in rows),
          sum(row["decoded_bytes"] for row in rows))
