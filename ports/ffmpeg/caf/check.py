"""Compare the actual CAF reader and writer with FFmpeg 8.1.1 and independently authored audio."""
import argparse
import json
import os
from pathlib import Path
import select
import struct
import subprocess
import threading
import time

PROBE = "stream=codec_name,codec_tag_string,sample_rate,channels,bits_per_sample,bit_rate,time_base,start_pts,duration_ts,nb_frames:packet=pts,dts,duration,size,pos,flags,side_data_list"


def run(args, data=None, check=True):
    proc = subprocess.run(args, input=data, capture_output=True, timeout=35)
    if proc.returncode < 0 or b"Sanitizer" in proc.stderr or b"runtime error:" in proc.stderr or (check and proc.returncode):
        raise ValueError((args, proc.returncode, proc.stderr[-1500:].decode(errors="replace")))
    return proc


def samples(count, channels):
    return [(((i*i*17 + i*31 + ch*12011) ^ (i << (ch+2))) & 65535) - 32768
            for i in range(count) for ch in range(channels)]


def raw16(values):
    return b"".join(struct.pack("<h", x) for x in values)


def desc(rate, tag, flags, block, frames, channels, bits):
    return (b"caff" + struct.pack(">HH", 1, 0) + b"desc" + struct.pack(">Q", 32) +
            struct.pack(">d4s5I", rate, tag, flags, block, frames, channels, bits))


def chunk(tag, data, size=None):
    return tag + struct.pack(">q", len(data) if size is None else size) + data


def pcm(flags, bits, channels, count):
    wire, expected = [], []
    for s in samples(count, channels):
        if flags & 1:
            wire.append(struct.pack(("<" if flags & 2 else ">") + ("f" if bits == 32 else "d"), s / 32768))
        else:
            value = s >> 8 if bits == 8 else s << (bits - 16)
            wire.append(value.to_bytes(bits // 8, "little" if flags & 2 else "big", signed=True))
        expected.append(s & ~255 if bits == 8 else s)
    return b"".join(wire), raw16(expected), bits // 8 * channels, 1


def ima(tag, channels, blocks):
    data, expected = [], []
    fpp, bpp = (64, 34*channels) if tag == b"ima4" else (57, 32*channels)
    for n in range(blocks):
        channel = [((n*19 + c*11) % 48 - 24)*128 for c in range(channels)]
        if tag == b"ima4":
            data.extend(struct.pack(">h", v) + bytes(32) for v in channel)
        else:
            data.extend(struct.pack("<hBB", v, 0, 0) for v in channel)
            data.append(bytes(bpp-4*channels))
        expected.extend(channel * fpp)
    return b"".join(data), raw16(expected), bpp, fpp


def probe(exe, path, data=None, interval=None):
    args = [exe, "-v", "error"]
    if interval:
        args.extend(["-read_intervals", interval])
    args += ["-show_streams", "-show_packets", "-show_entries", PROBE, "-of", "json", path]
    return json.loads(run(args, data).stdout)


def decode(exe, path, data=None):
    return run([exe, "-v", "error", "-threads", "1", "-i", path, "-c:a", "pcm_s16le",
                "-map", "0:a", "-threads", "1", "-f", "s16le", "pipe:1"], data).stdout


def mux(exe, output, raw, rate, channels, codec, metadata=False):
    flags = ["-metadata", "title=caf sample"] if metadata else []
    return run([exe, "-v", "error", "-y", "-fflags", "+bitexact", "-f", "s16le", "-ar", str(rate),
                "-ac", str(channels), "-i", "pipe:0", "-map_metadata", "-1", *flags,
                "-c:a", codec, "-threads", "1", "-flags:a", "+bitexact", "-fflags", "+bitexact", "-f", "caf", output], raw).stdout


def packets(info):
    return [[int(p[k]) for k in ("pts", "dts", "duration", "size", "pos")] for p in info["packets"]]


def independent(build, folder, name, rate, tag, flags, bits, channels, units, unknown):
    payload, expected, bpp, fpp = pcm(flags, bits, channels, units) if tag == b"lpcm" else ima(tag, channels, units)
    prefix = desc(rate, tag, flags, bpp, fpp, channels, bits)
    body = chunk(b"data", bytes(4) + payload, -1 if unknown else None)
    wire = prefix + body
    file = folder / (name + ".caf")
    file.write_bytes(wire)
    cases = {}
    for source, path, data in (("file", file, None), ("pipe", "pipe:0", wire)):
        infos = [probe(build[arm] / "ffprobe", path, data) for arm in ("stock", "vive")]
        assert infos[0] == infos[1]
        stream = infos[0]["streams"][0]
        assert int(stream["sample_rate"]) == int(rate) and stream["channels"] == channels
        assert [decode(build[arm] / "ffmpeg", path, data) for arm in ("stock", "vive")] == [expected, expected], name
        found = packets(infos[0]); pos = len(prefix) + 16; cursor = 0; actual_frames = 0
        for pts, dts, duration, size, offset in found:
            assert pts == dts == cursor and offset == pos, (name, source, found)
            actual = (size // bpp) * fpp
            assert duration == (4096 // bpp if unknown and fpp == 1 else actual), (name, source, found)
            assert size <= 4096 if fpp == 1 else size == bpp
            cursor += duration; pos += size; actual_frames += actual
        assert pos == len(wire) and actual_frames*channels*2 == len(expected)
        cases[source] = found
    return {"name": name, "wire_tag": tag.hex(), "file_rate": rate, "sample_rate": int(rate),
            "channels": channels, "bits": bits, "block_bytes": bpp, "frames_per_block": fpp,
            "open_data_chunk": unknown, "decoded_s16_bytes": len(expected), "packets": cases}


def chunks(wire):
    pos = 8
    while pos + 12 <= len(wire):
        tag = wire[pos:pos+4].decode("ascii")
        length, = struct.unpack_from(">q", wire, pos+4)
        stop = len(wire) if length == -1 else pos + 12 + length
        yield tag, length, wire[pos+12:stop]
        pos = stop


def paired(build, folder, codec, rate, channels, count):
    raw = raw16(samples(count, channels))
    row = {"codec": codec, "channels": channels, "rate": rate, "authored_samples": count, "outputs": {}}
    for target in ("file", "pipe"):
        wires, infos, decoded = [], [], {"file": [], "pipe": []}
        for arm in ("stock", "vive"):
            ff = build[arm] / "ffmpeg"
            file = folder / f"{arm}-{codec}.caf"
            if target == "pipe":
                wire = mux(ff, "pipe:1", raw, rate, channels, codec, metadata=True)
                file.write_bytes(wire)
            else:
                mux(ff, file, raw, rate, channels, codec, metadata=True)
                wire = file.read_bytes()
            wires.append(wire)
            info = probe(build[arm] / "ffprobe", "pipe:0" if target == "pipe" else file, wire if target == "pipe" else None)
            infos.append(info)
            for decoder in ("stock", "vive"):
                decoded["pipe"].append(decode(build[decoder] / "ffmpeg", "pipe:0", wire))
                decoded["file"].append(decode(build[decoder] / "ffmpeg", file))
        assert wires[0] == wires[1] and infos[0] == infos[1] and all(len(set(a)) == 1 for a in decoded.values()), (codec, target)
        if codec in ("pcm_s16le", "pcm_s16be", "pcm_s24le", "pcm_s24be", "pcm_s32le", "pcm_s32be", "pcm_f32le", "pcm_f64be"):
            assert all(a[0] == raw for a in decoded.values()), codec
        ck = list(chunks(wires[0])); data_len, = [n for t,n,_ in ck if t == "data"]
        assert (data_len == -1) == (target == "pipe")
        row["outputs"][target] = {"caf_bytes": len(wires[0]), "decoded_s16_bytes": {k: len(a[0]) for k,a in decoded.items()},
                                  "chunks": [[t,n] for t,n,_ in ck], "packets": packets(infos[0])}
    return row


def trimmed(build, folder):
    body, expected, block, frames = ima(b"ima4", 2, 9)
    priming, trailing = 7, 11
    prefix = desc(8000, b"ima4", 0, block, frames, 2, 4)
    data = chunk(b"data", bytes(4)+body)
    table = chunk(b"pakt", struct.pack(">qqII", 9, frames*9-priming-trailing, priming, trailing))
    rows = []
    for first in (False, True):
        wire = prefix + (table+data if first else data+table)
        file = folder / "trim.caf"
        file.write_bytes(wire)
        for carrier, path, src in (("file", file, None), ("pipe", "pipe:0", wire)):
            with_table = carrier == "file" or first
            infos = [probe(build[arm] / "ffprobe", path, src) for arm in ("stock", "vive")]
            assert infos[0] == infos[1]
            want = expected[4*priming:-4*trailing] if with_table else expected
            assert [decode(build[arm] / "ffmpeg", path, src) for arm in ("stock", "vive")] == [want,want]
            pkt = infos[0]["packets"]
            if with_table:
                assert int(pkt[0]["pts"]) == -priming and pkt[0]["side_data_list"][0]["skip_samples"] == priming
                assert int(pkt[-1]["duration"]) == frames-trailing and pkt[-1]["side_data_list"][0]["discard_padding"] == trailing
            rows.append({"packet_table_before_audio": first, "input": carrier, "trimmed": with_table,
                         "first_pts": int(pkt[0]["pts"]), "final_duration": int(pkt[-1]["duration"]), "decoded_s16_bytes": len(want)})
    return rows


def short_final_packet(build):
    body, expected, align, fpp = pcm(2, 16, 2, 5009)
    wire = desc(8000,b"lpcm",2,align,fpp,2,16) + chunk(b"data",bytes(4)+body,-1)
    rows = []
    for arm in ("stock", "vive"):
        out = run([build[arm] / "ffmpeg", "-v", "error", "-xerror", "-i", "pipe:0", "-threads", "1",
                   "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], wire, check=False)
        last = probe(build[arm] / "ffprobe", "pipe:0", wire)["packets"][-1]
        assert out.returncode and b"corrupt input packet" in out.stderr and expected.startswith(out.stdout)
        assert "C" in last["flags"] and int(last["size"]) < align * int(last["duration"])
        rows.append({"xerror_exit": out.returncode, "strict_decoded_prefix": len(out.stdout),
                     "default_decoded_bytes": len(decode(build[arm] / "ffmpeg", "pipe:0", wire)),
                     "last_size": int(last["size"]), "last_duration": int(last["duration"]), "last_flags": last["flags"]})
    assert rows[0] == rows[1]
    return rows[0]


def held_open(args, prefix, suffix, want):
    gate = threading.Event()
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        def producer():
            proc.stdin.write(prefix)
            proc.stdin.flush()
            gate.wait()
            proc.stdin.write(suffix)
            proc.stdin.close()
        thread = threading.Thread(target=producer, daemon=True)
        thread.start()
        output = bytearray()
        try:
            deadline = time.monotonic() + 15
            while want not in output:
                if not select.select([proc.stdout], [], [], max(0,deadline-time.monotonic()))[0]:
                    raise AssertionError("no complete audio packet before producer EOF")
                part = os.read(proc.stdout.fileno(), 65536)
                if not part:
                    raise AssertionError(proc.stderr.read())
                output += part
            assert proc.poll() is None
            gate.set()
            output += proc.stdout.read()
            thread.join(timeout=15)
            assert proc.wait(timeout=15) == 0, proc.stderr.read()
            return bytes(output)
        finally:
            gate.set()
            if proc.poll() is None:
                proc.kill()


def streaming(build):
    raw = raw16(samples(65536,2))
    header = desc(48000,b"lpcm",2,4,1,2,16)+chunk(b"data",bytes(4),-1)
    cut = 131072
    wires = []
    for arm in ("stock", "vive"):
        ff = build[arm] / "ffmpeg"
        common = [ff,"-v","error","-probesize","32","-analyzeduration","1","-threads","1"]
        decoded = held_open([*common,"-f","caf","-i","pipe:0","-c:a","pcm_s16le","-flush_packets","1",
                             "-f","s16le","pipe:1"], header+raw[:cut],raw[cut:],raw[:4096])
        assert decoded == raw
        encoded = held_open([*common,"-f","s16le","-ar","48000","-ac","2","-i","pipe:0","-map_metadata","-1",
                             "-c:a","copy","-fflags","+bitexact","-flush_packets","1","-f","caf","pipe:1"],
                            raw[:cut],raw[cut:],raw[:4096])
        assert next(payload for tag,_,payload in chunks(encoded) if tag=="data") == bytes(4)+raw
        wires.append(encoded)
    assert wires[0] == wires[1]
    return {"decoded_and_encoded_audio_before_input_eof": 4096, "complete_pcm_bytes": len(raw), "complete_caf_bytes": len(wires[0])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    build = {"stock": args.stock.resolve(), "vive": args.candidate.resolve()}
    written = []
    formats = [(b"lpcm", flags, bits) for flags, bits in
               ((0, 8), (0, 16), (2, 16), (0, 24), (2, 24), (0, 32), (2, 32),
                (1, 32), (3, 32), (1, 64), (3, 64))]
    formats += [(b"ima4", 0, 4), (b"ms\0\x11", 0, 4)]
    for i, (tag, flags, bits) in enumerate(formats):
        rate = 11025.75 if i == 2 else (8000, 44100, 48000)[i % 3]
        for channels in (1, 2):
            for unknown in (False, True):
                label = f"audio-{i}-{channels}-{int(unknown)}"
                written.append(independent(build, out, label, rate, tag, flags, bits,
                                           channels, 5009 if tag == b"lpcm" else 9, unknown))
    codecs = ("pcm_s8", "pcm_s16be", "pcm_s16le", "pcm_s24be", "pcm_s24le", "pcm_s32be", "pcm_s32le",
              "pcm_f32le", "pcm_f64be", "pcm_alaw", "pcm_mulaw", "adpcm_ima_qt", "adpcm_ima_wav")
    muxed = [paired(build, out, codec, (8000, 44100, 48000)[i % 3], 1 + i % 2, 5009)
             for i, codec in enumerate(codecs)]
    report = dict(independent=written, peer=muxed, trimmed=trimmed(build, out),
                  short_packet=short_final_packet(build), streaming=streaming(build))
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(written)} authored inputs and {len(muxed)} cross-decoded mux profiles matched, "
          "including fixed-packet duration, priming, remainder and incremental pipe output")


if __name__ == "__main__":
    main()
