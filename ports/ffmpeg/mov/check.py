"""Compare MOV packets, stream-copy commands and indexed reads with FFmpeg 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import select
import shlex
import subprocess

import fixtures

HERE = Path(__file__).resolve().parent
PACKET_FIELDS = ("stream_index", "pts", "dts", "duration", "size", "pos", "flags")


def invoke(command, data=None, check=True):
    p = subprocess.run(command, input=data, capture_output=True, timeout=20)
    if (b"Sanitizer" in p.stderr or b"runtime error:" in p.stderr or p.returncode < 0 or
            check and p.returncode != 0):
        raise AssertionError((command, p.returncode, p.stderr[-1000:]))
    return p


def oracle(stock, work):
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines() if "=" in line)
    names = ["avformat", "avcodec", "swresample", "avutil"]
    libs = [stock / f"lib{n}/lib{n}.a" for n in names]
    flags = [word for n in names for word in shlex.split(config["EXTRALIBS-" + n])]
    exe = work / "stock-seek"
    invoke([os.environ.get("CC", "cc"), "-I", stock, "-I", stock / "src", HERE / "stock_seek.c",
            *libs, *flags, "-o", exe])
    return exe


def stock_records(binary, src, pipe=None):
    run = invoke([binary, "-v", "error", "-show_packets", "-show_streams", "-show_data", "-of", "json",
                  src if pipe is None else "pipe:0"], pipe)
    rows = json.loads(run.stdout)
    streams = []
    for s in rows["streams"]:
        _, scale = s["time_base"].split("/")
        streams.append([str(v) for v in ("S", s["index"], int(s["id"], 0), s["codec_name"], scale,
                        s.get("width", 0), s.get("height", 0), s.get("sample_rate", 0), s.get("channels", 0), s["extradata_size"])])
    packets = []
    payloads = []
    for p in rows.get("packets", []):
        side = next((x for x in p.get("side_data_list", []) if x["side_data_type"] == "Skip Samples"), {})
        packets.append(["P", *[str(p[k]) for k in PACKET_FIELDS],
                        str(side.get("skip_samples", 0)), str(side.get("discard_padding", 0))])
        # ffprobe prints the first 39 columns as eight two-byte hex groups.
        blob = bytes.fromhex("".join(line.split(": ", 1)[1][:39] for line in p["data"].splitlines() if line))
        assert len(blob) == int(p["size"]), p
        payloads.append(blob)
    return streams, packets, payloads, run.stderr


def lines(body):
    return [row.split("\t") for row in body.decode().splitlines()]


def public_args(input_name, stream, output_format, output="pipe:1"):
    return ["-v", "error", "-y", "-f", "mov", "-i", input_name, "-map", stream, "-c", "copy", "-f", output_format, output]


def check_file(stock, app, cli, seek, path, result):
    data = path.read_bytes()
    ss, packets, contents, diagnostic = stock_records(stock / "ffprobe", path)
    assert not diagnostic
    for p, blob in zip(packets, contents):
        start, size = int(p[6]), int(p[5])
        assert data[start:start+size] == blob
    summary = {"name": path.name, "streams": len(ss), "packets": len(packets), "bytes": sum(map(len, contents))}
    for pipe in (False, True):
        body = data if pipe else None
        name = "-" if pipe else path
        ref_streams, ref_packets, ref_blobs, diag = stock_records(stock / "ffprobe", path, body)
        r = invoke([app, "--probe", name], body, check=False)
        rows = lines(r.stdout)
        assert rows == ref_streams + ref_packets, (path.name, pipe, rows[:5], ref_packets[:4])
        if not ref_packets:
            assert pipe and r.returncode == 0 and b"partial file" in diag and b"partial file" in r.stderr and not ref_blobs
            summary["tail_moov_pipe"] = {"stock_probe_exit": 0, "vive_probe_exit": 0, "packets": 0}
            continue
        assert r.returncode == 0 and not diag
        for st, stream in enumerate(ref_streams):
            expected = b"".join(blob for p, blob in zip(ref_packets, ref_blobs) if int(p[1]) == st)
            assert invoke([app, "--copy", str(st), name], body).stdout == expected
            formats = ["data", "adts"] if stream[3] == "aac" else ["data"]
            for fmt in formats:
                args = public_args("pipe:0" if pipe else path, "0:" + str(st), fmt)
                ref = invoke([stock / "ffmpeg", *args], body)
                actual = invoke([cli, *args], body)
                assert ref.stdout == actual.stdout and (fmt != "data" or actual.stdout == expected), (path, pipe, st, fmt)
                result["stock_stream_copies"] += 1
        result["packet_observations"] += len(ref_packets)
        result["packet_bytes_compared"] += sum(map(len, ref_blobs))
    for st in range(len(ss)):
        sync = [p for p in packets if int(p[1]) == st and p[7][0] == "K"]
        # Test both sides of the first, middle and last keyframes on both timelines.
        ticks = {-1, 0, 6000, 26000, 30032, 50000, 88700}
        for p in (sync[0], sync[len(sync)//2], sync[-1]):
            for stamp in (int(p[2]), int(p[3])):
                ticks.update((stamp-1, stamp, stamp+1))
        ref = invoke([seek, path, str(st), *map(str, sorted(ticks))]).stdout.decode().splitlines()
        assert len(ref) == len(ticks)
        for line in ref:
            tick, pts, dts, pos, size = map(int, line.split())
            args = [str(st), str(tick), path]
            entry, = lines(invoke([app, "--seek", *args]).stdout)
            assert [int(entry[k]) for k in (2,3,6,5)] == [pts,dts,pos,size], (path, st, tick, entry, line)
            assert invoke([app, "--seek-copy", *args]).stdout == data[pos:pos+size]
            result["public_index_seeks"] += 1
    result["fixtures"].append(summary)


def live_and_truncated(stock, app, probe, work, path):
    data = path.read_bytes()
    _, packets, contents, _ = stock_records(stock / "ffprobe", path)
    first, second = packets[:2]
    assert first[1] == second[1]
    st = first[1]
    stop = int(first[6]) + int(first[5])
    args = public_args("pipe:0", "0:" + st, "data")
    with subprocess.Popen([app, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        p.stdin.write(data[:stop])
        p.stdin.flush()
        assert select.select([p.stdout], [], [], 5)[0], "no packet before producer closed or continued"
        prefix = os.read(p.stdout.fileno(), len(contents[0]))
        assert prefix == contents[0] and p.poll() is None
        rest, err = p.communicate(data[stop:], timeout=10)
        assert not p.returncode and not err and prefix + rest == b"".join(b for row,b in zip(packets,contents) if row[1]==st)
    cutoff = int(second[6]) + int(second[5])//2
    partial = data[:cutoff]
    damaged = work / "partial.mp4"
    damaged.write_bytes(partial)
    rows = []
    for source, body in ((damaged, None), ("pipe:0", partial)):
        args = public_args(source, "0:" + st, "data")
        streams, pkts, blobs, diag = stock_records(stock / "ffprobe", damaged, body)
        actual = invoke([probe, "--probe", "-" if body else damaged], body)
        assert lines(actual.stdout) == streams+pkts and [p[7] for p in pkts] == [first[7], "__C"]
        assert pkts[-1][5] == str(int(second[5])//2) and diag and b"partial media" in actual.stderr
        for strict in (False, True):
            errors = ["-xerror"] if strict else []
            c = invoke([app, *errors, *args], body, check=False)
            reference = invoke([stock / "ffmpeg", *errors, *args], body, check=False)
            expect = contents[0] if strict else b"".join(blobs)
            assert c.returncode == reference.returncode == (183 if strict else 0) and c.stdout == reference.stdout == expect
            rows.append({"transport": "file" if body is None else "pipe", "xerror": strict,
                         "exit": c.returncode, "bytes": len(c.stdout), "probe_flags": pkts[-1][7]})
    return {"before_eof_bytes": len(prefix), "producer_open": True, "truncated_second_sample": rows}


def late_movie(stock, app, cli, work, tail, seed):
    data = tail.read_bytes()
    rows = []
    for strict in (False, True):
        flags = ["-xerror"] if strict else []
        for existed in (False, True):
            outputs = []
            for name, exe in (("stock", stock / "ffmpeg"), ("vive", cli)):
                dest = work / f"late-{name}-{strict}-{existed}.data"
                dest.unlink(missing_ok=True)
                if existed:
                    dest.write_bytes(b"old data")
                p = invoke([exe, *flags, *public_args("pipe:0", "0:v:0", "data", dest)], data, check=False)
                assert b"partial file" in p.stderr
                outputs.append((p.returncode, dest.read_bytes()))
            assert outputs[0] == outputs[1] == ((183 if strict else 0), b"")
            rows.append({"xerror": strict, "existed": existed, "exit": outputs[0][0], "bytes": 0})
    # ffprobe does not implement ffmpeg's -xerror CLI option.
    rejected = invoke([stock / "ffprobe", "-xerror", "-f", "mov", "pipe:0"], data, check=False)
    unsupported = invoke([app, "--probe", "-xerror", "-"], data, check=False)
    assert rejected.returncode == unsupported.returncode == 1 and b"Option not found" in rejected.stderr
    tiny = work / "small-late.mp4"
    invoke([stock / "ffmpeg", "-v", "error", "-y", "-i", seed, "-c", "copy", "-frames:v", "3", tiny])
    tiny_bytes = tiny.read_bytes()
    assert len(tiny_bytes) <= 32768
    streams, pkts, blobs, diag = stock_records(stock / "ffprobe", tiny, tiny_bytes)
    assert len(pkts) == 3 and not diag and lines(invoke([app, "--probe", "-"], tiny_bytes).stdout) == streams+pkts
    assert invoke([cli, *public_args("pipe:0", "0:v:0", "data")], tiny_bytes).stdout == b"".join(blobs)
    return {"late_large_pipe": rows, "probe_xerror_exit": rejected.returncode,
            "small_tail_pipe": {"file_bytes": len(tiny_bytes), "packets": len(pkts), "payload_bytes": sum(map(len, blobs))}}


def malformed(app, cli, work, fixtures_by_name):
    classic = fixtures_by_name["tail.mp4"].read_bytes()
    frag = fixtures_by_name["fragments.mp4"].read_bytes()
    cases = {}
    def change(source, tag, delta, replacement):
        data = bytearray(source)
        pos = data.index(tag) + 4 + delta
        data[pos:pos + len(replacement)] = replacement
        return data
    cases["stsc wrong description"] = change(classic, b"stsc", 16, bytes(4))
    cases["stco inside metadata"] = change(classic, b"stco", 8, bytes(4))
    cases["stts exhausted run"] = change(classic, b"stts", 8, bytes(4))
    cases["nonunit edit rate"] = change(classic, b"elst", 16, bytes(4))
    cases["fragment missing track"] = change(frag, b"tfhd", 4, bytes(4))
    cases["short trun"] = change(frag, b"trun", 4, bytes([0xff])*4)
    cases["extended length below header"] = bytes.fromhex("000000016d6f6f76000000000000000f")
    dest = work / "existing.dat"
    sentinel = b"keep this output"
    rows = {}
    for label, body in cases.items():
        path = work / "invalid.mp4"
        path.write_bytes(body)
        c = invoke([app, "--probe", path], check=False)
        assert c.returncode == 1 and c.stderr.startswith(b"MOV:"), (label,c)
        dest.write_bytes(sentinel)
        failed = invoke([cli, *public_args(path, "0:v:0", "data", dest)], check=False)
        assert failed.returncode and dest.read_bytes() == sentinel, (label, failed.stderr)
        rows[label] = c.stderr.decode().strip()
    return rows


def run(stock, app, cli, mutant, work, encoder):
    work.mkdir(parents=True, exist_ok=True)
    header = invoke([stock / "ffmpeg", "-version"]).stdout.decode().splitlines()
    assert header[0].startswith("ffmpeg version 8.1.1 ")
    seed = work / "video.mp4"
    fixtures.video_seed(encoder, seed)
    paths = [seed, *fixtures.build(stock, work, seed)]
    lookup = {p.name:p for p in paths}
    result = {"upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1", "stock": header[:3],
              "h264_seed_encoder": invoke([encoder, "-version"]).stdout.decode().splitlines()[0],
              "packet_observations": 0, "packet_bytes_compared": 0, "public_index_seeks": 0,
              "stock_stream_copies": 0, "fixtures": []}
    seek = oracle(stock, work)
    for path in paths:
        check_file(stock, app, cli, seek, path, result)
    result["live"] = live_and_truncated(stock, cli, app, work, lookup["fragments.mp4"])
    result["lookback"] = late_movie(stock, app, cli, work, lookup["tail.mp4"], seed)
    result["refusals"] = malformed(app, cli, work, lookup)
    if mutant:
        fragment = lookup["fragments.mp4"]
        production = lines(invoke([app, "--probe", fragment]).stdout)
        altered = lines(invoke([mutant, "--probe", fragment]).stdout)
        assert len(altered) == len(production)
        changes = [(a,b) for a,b in zip(production,altered) if a != b]
        assert changes and all(a[:2]+a[3:]==b[:2]+b[3:] and b[2]==b[3] for a,b in changes), changes[:1]
        result["source_mutant"] = {"changed_pts": len(changes), "first_stock_pts": int(changes[0][0][2]),
                                   "first_mutated_pts": int(changes[0][1][2])}
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--app", type=Path, required=True)
    p.add_argument("--cli", type=Path, help="combined standalone FFmpeg dispatcher, if available")
    p.add_argument("--mutant", type=Path)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--report", type=Path, required=True)
    p.add_argument("--seed-encoder", type=Path, required=True, help="ffmpeg with libx264, used only for the authored H.264 seed")
    a = p.parse_args()
    result = run(a.stock.resolve(), a.app.resolve(), (a.cli or a.app).resolve(), a.mutant and a.mutant.resolve(),
                 a.work.resolve(), a.seed_encoder.resolve())
    a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["packet_observations"], "packet observations,", result["public_index_seeks"], "public index seeks")
