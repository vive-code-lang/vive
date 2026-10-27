"""Exercise automatic PCM rechunking through the D-Cinema, MXF and GXF muxers."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

def frame_sizes(wire):
    offset = 0
    while offset < len(wire):
        size, _ = struct.unpack_from(">HH", wire, offset)
        offset += 4
        yield len(wire[offset:offset + size])
        offset += size

def input_pcm(count):
    return b"".join(struct.pack("<h", (i * 257 + c * 1021) % 65536 - 32768)
                    for i in range(count) for c in range(6))

def run(exe, args, data=None):
    return subprocess.run([exe, *map(str, args)], input=data, capture_output=True, timeout=60)

def grade(build, originals, mxf, lavf, work):
    arms = ("stock", "vive")
    for arm in arms:
        (work / arm).mkdir(exist_ok=True, parents=True)
    rows = []
    daud = originals / "d-cinema/THX_Science_FLT_1920-partial.302"
    movies = [
        ("daud", daud, ["-map", "0:a:0"]),
        ("mxf", mxf / "Sony-00001.mxf", ["-map", "0:v:0", "-map", "0:a:0"]),
        ("mxf", mxf / "omneon_8.3.0.0_xdcam_startc_footer.mxf", ["-map", "0:v:0", "-map", "0:a:0"]),
        ("mxf_opatom", mxf / "opatom_missing_index.mxf", ["-map", "0:a:0"]),
        ("mxf_d10", lavf / "lavf.mxf_d10", ["-map", "0:v:0", "-map", "0:a:0"]),
        ("gxf", lavf / "lavf.gxf", ["-map", "0:v:0", "-map", "0:a:0"]),
    ]
    for fmt, source, maps in movies:
        for transport in ("file", "pipe"):
            results = []
            for arm in arms:
                tool = build / arm
                # GXF records the output basename in its material description.
                target = work / arm / (source.stem + "-" + transport + "." + fmt)
                inp = "pipe:0" if transport == "pipe" else source
                data = source.read_bytes() if transport == "pipe" else None
                input_format = ["-f", "daud"] if fmt == "daud" else []
                command = ["-y", "-v", "error", "-fflags", "+bitexact", *input_format, "-i", inp, *maps,
                           "-c", "copy", "-fflags", "+bitexact", "-map_metadata", "-1", "-f", fmt, target]
                result = run(tool / "ffmpeg", command, data)
                wire = target.read_bytes() if target.is_file() else b""
                if not wire:
                    results.append((result.returncode, wire, (), b""))
                    continue
                probe = run(tool / "ffprobe", ["-v", "error", "-select_streams", "a", "-show_entries",
                    "packet=pts,dts,duration,size,flags", "-of", "json", target])
                packets = json.loads(probe.stdout)["packets"]
                decoded = run(tool / "ffmpeg", ["-v", "error", "-i", target, "-map", "0:a:0",
                              "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"])
                assert probe.returncode == decoded.returncode == 0 and packets and decoded.stdout, (source, arm)
                results.append((result.returncode, wire, packets, decoded.stdout))
            assert results[0] == results[1], (fmt, source.name, transport)
            rc, wire, packets, pcm = results[0]
            assert rc == 0 and wire, (fmt, source.name, transport, rc)
            rows.append(dict(format=fmt, source=source.name, transport=transport, status=rc,
                             wire_bytes=len(wire), packets=len(packets), pcm_bytes=len(pcm),
                             durations=sorted({p.get("duration") for p in packets if "duration" in p})))
    for n in (1, 1999, 2000, 2001, 5999, 6000, 13901):
        data = input_pcm(n)
        outputs = [run(build / arm / "ffmpeg", ["-v","error","-f","s16le","-ar","96000",
                       "-ch_layout","5.1(side)","-i","pipe:0","-c:a","pcm_s24daud","-f","daud","pipe:1"], data)
                   for arm in arms]
        assert all(r.returncode == 0 for r in outputs)
        assert outputs[0].stdout == outputs[1].stdout
        chunks = list(frame_sizes(outputs[0].stdout))
        assert chunks == [36000] * (n // 2000) + ([18 * (n % 2000)] if n % 2000 else [])
        rows.append(dict(format="daud", source="generated PCM", samples=n, wire_bytes=len(outputs[0].stdout),
                         packets=len(chunks)))
    return rows

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "originals", "mxf", "lavf", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    rows = grade(args.build.resolve(), args.originals.resolve(), args.mxf.resolve(), args.lavf.resolve(), args.work.resolve())
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(len(rows), sum(r["wire_bytes"] for r in rows), sum(r.get("pcm_bytes", 0) for r in rows))
