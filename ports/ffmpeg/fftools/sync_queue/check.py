"""Compare complete limited, shortest-stream, stream-copy and fixed-frame-size jobs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def y4m(rate, n, first):
    header = f"YUV4MPEG2 W32 H24 F{rate}:1 Ip A1:1 C420jpeg\n".encode()
    return header + b"".join(b"FRAME\n" + bytes((first + j * 3 + j // 32 + i * 5) & 255 for j in range(1152))
                             for i in range(n))


def check(stock, candidate, audio):
    quiet = ["-nostdin", "-y", "-hide_banner", "-v", "error"]
    encode = ["-threads:v", "1", "-c:v", "mpeg4", "-flags:v", "+bitexact", "-fflags", "+bitexact"]
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        left, right = root / "left.y4m", root / "right.y4m"
        left.write_bytes(y4m(4, 4, 11))
        right.write_bytes(y4m(6, 10, 37))
        for name, path in [("left", left), ("right", right)]:
            subprocess.run([stock, *quiet, "-bitexact", "-i", path, *encode, root / (name + ".mkv")], check=True)
        inputs = ["-bitexact", "-i", left, "-i", right, "-map", "0:v", "-map", "1:v"]
        copy = ["-i", root / "left.mkv", "-i", root / "right.mkv", "-map", "0:v", "-map", "1:v", "-c", "copy",
                "-fflags", "+bitexact"]
        # Feed the short-buffer probe from one demuxer so both binaries see the
        # same interleaved packet order before the queue advances its head.
        offset = root / "offset.mkv"
        subprocess.run([stock, *quiet, "-bitexact", "-i", left, "-itsoffset", "0.6", "-i", right,
                        "-map", "0:v", "-map", "1:v", *encode, offset], check=True)
        cases = [
            ("unequal-streams", [*inputs, *encode], False),
            ("shortest-encoded", [*inputs, "-shortest", *encode], False),
            ("shortest-packets", [*copy, "-shortest"], False),
            ("max-frames", [*inputs, "-frames:v:0", "2", *encode], False),
            ("offset-short-buffer", ["-bitexact", "-i", offset, "-map", "0:v", "-c", "copy", "-shortest",
                                     "-shortest_buf_duration", "0.01", "-fflags", "+bitexact"], False),
        ]
        if audio:
            samples = 18013
            pcm = root / "input.pcm"
            pcm.write_bytes(b"".join(struct.pack("<hh", ((i * 73) & 65535) - 32768, ((i * 19) & 65535) - 32768)
                                     for i in range(samples)))
            source = ["-bitexact", "-f", "s16le", "-ar", "48000", "-ac", "2", "-i", pcm]
            aac = ["-c:a", "aac", "-flags:a", "+bitexact", "-fflags", "+bitexact",
                   "-stats_enc_pre:a", "samples.txt", "-stats_enc_pre_fmt:a", "{samp} {sn} {pts}"]
            for size in (313, 2304):
                cases.append((f"audio-block-{size}", [*source, "-af", f"asetnsamples=n={size}:p=0", *aac], True))
            cases.append(("audio-video-shortest", [*source, "-i", right, "-map", "1:v", "-map", "0:a",
                                                    "-af", "asetnsamples=n=313:p=0", "-shortest", *encode, *aac], True))
        results = []
        native = root / "stock"
        checked = root / "candidate"
        native.mkdir()
        checked.mkdir()
        probe = stock.with_name("ffprobe")
        for name, args, capture_samples in cases:
            captures = []
            for exe, d in [(stock, native), (candidate, checked)]:
                log = ["-loglevel", "debug"] if name == "offset-short-buffer" else []
                run = subprocess.run([exe, *quiet, *args, *log, "output.mkv"], cwd=d, capture_output=True)
                if run.returncode:
                    raise RuntimeError((name, exe, run.returncode, run.stderr))
                pulses = [line.split(b"sq: ", 1)[1] for line in run.stderr.splitlines() if b"overflow heardbeat" in line]
                captures.append(((d / "output.mkv").read_bytes(), (d / "samples.txt").read_bytes() if capture_samples else b"", pulses))
            if captures[0] != captures[1] or not captures[0][0]:
                raise ValueError((name, [len(x[0]) for x in captures], [x[1] for x in captures]))
            result = subprocess.check_output([probe, "-v", "error", "-show_packets", "-show_entries",
                                              "packet=stream_index,pts,dts,duration,size", "-of", "json", native / "output.mkv"])
            packets = json.loads(result)["packets"]
            counts = Counter(p["stream_index"] for p in packets)
            row = dict(case=name, exit_code=0, bytes=len(captures[0][0]), packets_by_stream=dict(counts))
            if name == "offset-short-buffer":
                assert captures[0][2], "no overflow heartbeat"
                row["heartbeat_events"] = len(captures[0][2])
            if name == "unequal-streams":
                assert counts == {0: 4, 1: 10}, counts
            if name == "shortest-encoded" or name == "shortest-packets":
                assert counts[0] == 4 and 0 < counts[1] < 10, counts
            if name == "max-frames":
                assert counts[0] == 2, counts
            if capture_samples:
                pieces = [int(line.split()[0]) for line in captures[0][1].splitlines()]
                assert pieces and max(pieces) <= 1024, pieces
                if name.startswith("audio-block"):
                    assert sum(pieces) == samples and all(x == 1024 for x in pieces[:-1]), pieces
                row["audio_samples"] = sum(pieces)
                row["audio_frames"] = len(pieces)
                row["final_audio_frame"] = pieces[-1]
            results.append(row)
        return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--audio", action="store_true", help="Use a stock build with PCM, AAC and asetnsamples.")
    args = p.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve(), args.audio), indent=2))
