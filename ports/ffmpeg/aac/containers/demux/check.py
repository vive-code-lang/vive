"""Compare registered ADTS and LOAS demuxing, AVIO state, tags and decoded audio."""
import argparse
import itertools
import json
import shlex
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT))
from aac.containers.demux.build import ADTS, LOAS
from upstream.avcodec_client import compile_client


def run(command, **kwargs):
    return subprocess.run(command, capture_output=True, check=True, **kwargs).stdout


def ffmpeg(build, *args, data=None):
    return run([build / "ffmpeg", "-nostdin", "-v", "error", *args], input=data)


def frames(data, codec):
    result = []
    at = 0
    while at < len(data):
        if codec == "aac":
            size = (int.from_bytes(data[at + 3:at + 6], "big") >> 5) & 8191
        else:
            size = (int.from_bytes(data[at:at + 3], "big") & 8191) + 3
        if size < 7 or at + size > len(data):
            raise ValueError(f"bad generated {codec} frame at {at}")
        result.append(data[at:at + size])
        at += size
    return result


def synthetic(codec, size=17, layer=0):
    if codec == "aac":
        h = bytes([255, 0xf1 | (layer << 1), 0x50, 0x80 | (size >> 11),
                   (size >> 3) & 255, ((size & 7) << 5) | 31, 252])
    else:
        h = (0x56e000 | (max(3, size) - 3)).to_bytes(3, "big")
    return h + bytes([0x73]) * max(0, size - len(h))


def synsafe(n):
    return bytes((n >> 21, (n >> 14) & 127, (n >> 7) & 127, n & 127))


def id3(key, value):
    frame = key + synsafe(len(value)) + bytes(2) + value
    return b"ID3\x04\0\0" + synsafe(len(frame)) + frame


def ape():
    key, value = b"Artist\0", b"Seekable tag"
    item = struct.pack("<II", len(value), 0) + key + value
    footer = b"APETAGEX" + struct.pack("<4I", 2000, len(item)+32, 1, 0) + bytes(8)
    return item + footer


def direct(clients, codec, packet_size, rows):
    tape = ("\n".join(rows) + "\n").encode()
    orig, new = [run([client, codec, str(packet_size)], input=tape) for client in clients]
    if orig != new:
        at = next((i for i, (a, b) in enumerate(zip(orig, new)) if a != b), min(len(orig), len(new)))
        raise ValueError(f"{codec}/{packet_size} differs at observation byte {at}: {orig[at:at+60]!r} != {new[at:at+60]!r}")
    return orig


def probe(clients, codec, authentic):
    unit = synthetic(codec)
    specimens = [lead + unit * n + tail for lead, n, tail in itertools.product(
        [b"", b"Z", bytes(7)], (0, 1, 2, 3, 4, 99, 100, 101, 103), [b"", b"junk", b"ZZZZZZZZ"])]
    for n in (0, 3, 6, 7, 8, 111, 8191):
        for layer in (0, 1, 2, 3) if codec == "aac" else (0,):
            specimens.extend((synthetic(codec, n, layer)[:19] * 3, unit + synthetic(codec, n, layer)))
    specimens += [(unit * 4)[:i] for i in range(len(unit) * 4 + 1)]
    specimens += [b"x" + unit * i + b"bad gap" + unit * j for i in (2, 3, 101) for j in (0, 1, 3)]
    specimens.append(authentic[:2048])
    rows = ["B " + (s.hex() or "-") for s in specimens]
    observations = direct(clients, codec, 0, rows)
    strong, weak = direct(clients, codec, 0, ["B " + (unit * 3).hex(), "B " + unit.hex()]).splitlines()
    if strong.split()[1] != b"51" or weak.split()[1] != (b"1" if codec == "aac" else b"0"):
        raise ValueError(f"{codec} strong/weak probe behavior differs")
    print(f"{codec}: {len(rows)} probe inputs and automatic format selections matched ({len(observations)} bytes)")


def avio(clients, codec, units):
    a, b, c = units[:3]
    cases = [a+b+c, b"garbage"+a+b, a+b"between frames"+b+c, a+b[:2]]
    cases.extend(a[:cut] for cut in (0,1,2,3,6,7,8,len(a)-1))
    tag = id3(b"TIT2", b"\x03between")
    if codec == "aac":
        private = id3(b"PRIV", b"Vive\0inband")
        cases.extend([a+tag+b+c, tag+a+b, a+tag+private+b, a+tag[:-3], a+b"ID3\xff"+bytes(7)+b,
                      a+b+c+ape(), a+b+c+b"TAG"+b"end".ljust(30,b" ")+bytes(95)])
    def line(data, chunk, seek, refused, budget, raw):
        return f"R {chunk} {seek} {refused} {budget} {raw} {data.hex() or '-'}"
    rows = [line(d,n,s,-1,2048,r) for d,n,s,r in itertools.product(cases, (1,7,37), (0,1), (0,1))]
    rows += [line(a+tag+b, n, seek, at, 2048, raw)
             for at,n,seek,raw in itertools.product((0,1,6,7,9,len(a),len(a)+8), (1,37), (0,1), (0,1))]
    if codec == "aac":
        rows += [line(b"Z"*n+a+b,3,0,-1,budget,r)
                 for n,budget,r in itertools.product((1,7,31,32,33), (1,2,7,8,31,32,33,34), (0,1))]
    sizes = (0,) if codec == "aac" else (1,7,193)
    for size in sizes:
        out = direct(clients, codec, size, rows)
        if b"codec=" not in out or b"clock=1/28224000" not in out or b"err=-5" not in out:
            raise ValueError("missing stream clock, data or failed read observations")
        if codec == "aac" and not all(s.hex().encode() in out for s in (b"between", b"inband", b"Seekable tag")):
            raise ValueError("missing in-band or seekable metadata")
        print(f"{codec}/{size}: {len(rows)} custom AVIO histories and {out.count(b'P ')} packet read statuses matched")


def reference_audio(build, samples, work, raw_loas):
    adts = "aac-ct-sbr_i-ps_i.aac"
    run(["make", "-s", "-C", build, "SAMPLES=" + str(samples), "fate-" + adts])
    if (build / "tests/data/fate" / (adts + ".rep")).read_text().split(":")[:2] != [adts, "0"]:
        raise ValueError("missing ADTS FATE report")
    name = "aac-latm_000000001180bc60"
    reports = work / "tests/data/fate"
    reports.mkdir(parents=True)
    for tool in ("base64", "tiny_psnr"):
        (work / "tests" / tool).symlink_to(build / "tests" / tool)
    command = shlex.join(["pcm", "-f", "loas", "-i", str(raw_loas)])
    run([build / "src/tests/fate-run.sh", "fate-" + name, samples, "", build, command, "oneoff",
         samples / "aac/latm_000000001180bc60.s16", "2"], cwd=work)
    if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
        raise ValueError("missing raw LOAS PCM reference report")


def check(stock, checked, samples):
    for obj, roots in (("libavformat/aacdec", ADTS), ("libavformat/loasdec", LOAS),
                       ("libavformat/rawdec", ("raw_partial_packet",))):
        expected = {"vive_" + n for n in roots}
        for build, wanted in ((stock, set()), (checked, expected)):
            imports = {s.lstrip("_") for s in run(["nm", "-u", build / (obj + ".o")]).decode().split()}
            if imports & expected != wanted:
                raise ValueError(f"{build}/{obj} registration does not use the expected callbacks")
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        clients = [compile_client(build, HERE/"probe.c", w/name, flags=("-std=gnu11",))
                   for build,name in ((stock,"stock"),(checked,"checked"))]
        mp4 = samples / "aac/al04_44.mp4"
        for codec, fmt in (("aac","adts"),("loas","latm")):
            encoded = ffmpeg(stock, "-i", mp4, "-map", "0:a:0", "-frames:a", "9", "-c:a", "copy", "-f", fmt, "pipe:1")
            units = frames(encoded, codec)
            probe(clients, codec, encoded)
            avio(clients, codec, units)
            for target in (("copy", fmt), ("pcm_s16le","s16le")):
                results = [ffmpeg(b, "-f", codec, "-i", "pipe:0", "-c:a", target[0], "-f", target[1], "pipe:1",
                                  data=encoded) for b in (stock, checked)]
                if not results[0] or results[0] != results[1]:
                    raise ValueError(f"{codec} {target[0]} stream output differs")
            print(f"{codec}: {len(units)} original access units remuxed and decoded over a pipe")
        for name in ("ct_faac-adts.aac", "id3v1.aac", "id3v2.aac", "id3v2_two_tags.aac"):
            args = ["-v","quiet","-show_entries","format_tags:packet=pts,dts,duration,size,pos","-of","json",samples/"aac"/name]
            rows = [json.loads(run([b/"ffprobe", *args])) for b in (stock,checked)]
            if rows[0] != rows[1] or not rows[0].get("packets"):
                raise ValueError(f"packet timing or tags differ for {name}")
        print("four original ADTS FATE streams matched packet metadata and tags")
        ts = samples / "aac/latm_000000001180bc60.mpg"
        original = ffmpeg(stock, "-i",ts,"-map","0:a:0","-c:a","copy","-f","latm","pipe:1")
        pcm = ffmpeg(stock,"-i",ts,"-c:a","pcm_s16le","-f","s16le","pipe:1")
        raw_loas = w / "original.loas"
        raw_loas.write_bytes(original)
        for name, build in (("orig", stock), ("new", checked)):
            reference_audio(build, samples, w / name, raw_loas)
            decoded = ffmpeg(build,"-f","loas","-i","pipe:0","-c:a","pcm_s16le","-f","s16le","pipe:1",data=original)
            if not pcm or decoded != pcm:
                raise ValueError("LOAS demux of the original transport did not preserve decoded audio")
        print(f"original LATM transport: {len(original)} LOAS bytes and {len(pcm)} PCM bytes matched")
        print("official HE-AAC and LATM PCM references passed through both input formats")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    a=p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve())
