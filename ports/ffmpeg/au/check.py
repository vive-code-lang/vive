"""Compare registered AU demuxing and muxing with FFmpeg's pinned native build."""
import argparse
import json
import os
from pathlib import Path
import random
import struct
import subprocess

import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def run(args, data=None, ok=True, env=None):
    p = subprocess.run([str(x) for x in args], input=data, capture_output=True, env=env)
    if ok and p.returncode:
        raise RuntimeError((args, p.stderr.decode(errors="replace")))
    return p


def client(target, source, path):
    link = client_link(target)
    index = link.index("ffprobe_g")
    link[index:index + 1] = [path, "-std=c11", "-I", target, "-I", (target / "src").resolve(),
                             "-I", (target / "src/compat/stdbit").resolve(), HERE / source]
    subprocess.run(link, cwd=target, check=True)


def probe(exe, path, data=None, force=False):
    cmd = [exe, "-v", "error", "-show_error", "-show_format", "-show_streams", "-show_packets",
           "-show_data", "-of", "json"]
    if force:
        cmd += ["-f", "au"]
    p = run([*cmd, "-i", path], data, ok=False)
    return p.returncode, json.loads(p.stdout)


def mux(exe, fmt, data, rate, ch, path, metadata):
    opts = [arg for pair in metadata for arg in ("-metadata", "=".join(pair))]
    p = run([exe, "-v", "error", "-nostdin", "-fflags", "+bitexact", "-f", fmt, "-ar", rate, "-ac", ch,
             "-i", "pipe:0", "-map_metadata", "-1", *opts, "-c:a", "copy", "-f", "au", "-y", path], data)
    return p.stdout if path == "pipe:1" else path.read_bytes()


def au(tag, rate, ch, data, note=b"", size=None, offset=None):
    return struct.pack(">6I", 0x2e736e64, 24 + len(note) if offset is None else offset,
                       len(data) if size is None else size, tag, rate, ch) + note + data


def packet_fields(file):
    return struct.unpack(">6I", file[:24])


def exercise(arms, work):
    clients = {k: work / ("client-" + k) for k in arms}
    for k, target in arms.items():
        client(target, "client.c", clients[k])
    codecs = (("s16be", "pcm_s16be", 3, 2), ("mulaw", "pcm_mulaw", 1, 1), ("s8", "pcm_s8", 2, 1),
              ("f32be", "pcm_f32be", 6, 4), ("f64be", "pcm_f64be", 7, 8),
              ("s24be", "pcm_s24be", 4, 3), ("s32be", "pcm_s32be", 5, 4), ("alaw", "pcm_alaw", 27, 1))
    rows = []
    for fmt, codec, tag, width in codecs:
        for rate, ch, count in ((8000, 1, 8807), (44100, 2, 45679), (32000, 3, 131)):
            data = random.Random(rate + tag).randbytes(count * width * ch)
            note = [("ARTIST", "AU artist"), ("title", "title with = and space"), ("genre", "test"),
                    ("ignored", "not serialized")] if ch == 2 else []
            raw = work / "input.raw"
            raw.write_bytes(data)
            row = dict(format=fmt, codec=codec, rate=rate, channels=ch, samples=count, pcm_bytes=len(data))
            for sink in ("file", "pipe"):
                path = work / f"{fmt}-{ch}.au" if sink == "file" else "pipe:1"
                files = [mux(t / "ffmpeg", fmt, data, rate, ch, path, note) for t in arms.values()]
                assert files[0] == files[1]
                magic, header, size, ident, hz, nch = packet_fields(files[0])
                assert (magic, ident, hz, nch) == (0x2e736e64, tag, rate, ch)
                assert size == (len(data) if sink == "file" else 0xffffffff)
                assert files[0][header:] == data
                answers = [probe(t/"ffprobe", path if sink == "file" else "pipe:0", None if sink == "file" else files[0]) for t in arms.values()]
                assert answers[0] == answers[1] and answers[0][0] == 0
                packets = answers[0][1]["packets"]
                assert sum(int(p["size"]) for p in packets) == len(data)
                assert [int(p["pts"]) for p in packets] == [int(p["dts"]) for p in packets]
                cp = [run([c, "read", path if sink=="file" else "pipe:0"], None if sink=="file" else files[0]) for c in clients.values()]
                assert cp[0].stderr == cp[1].stderr and cp[0].stdout == cp[1].stdout == data
                row[sink] = dict(file_bytes=len(files[0]), header_bytes=header, header_data_size=size,
                                 packets=[[int(p["pos"]),int(p["pts"]),int(p["duration"]),int(p["size"])] for p in packets],
                                 format_tags=answers[0][1]["format"].get("tags",{}))
            saved = work / f"{fmt}-{ch}.au"
            seek = [run([c, "seek", saved]) for c in clients.values()]
            assert seek[0].stdout == seek[1].stdout and seek[0].stderr == seek[1].stderr
            assert b"seek " in seek[0].stderr
            row["public_seek_trace"] = seek[0].stderr.decode().splitlines()
            for sink in ("file", "pipe"):
                dest = work / "client.au" if sink=="file" else "pipe:1"
                outputs = []
                for c in clients.values():
                    p = run([c,"write",dest,raw,codec,rate,ch])
                    outputs.append(dest.read_bytes() if sink=="file" else p.stdout)
                assert outputs[0] == outputs[1]
                _, head, coded, *_ = packet_fields(outputs[0])
                assert outputs[0][head:] == data
                assert coded == (len(data) if sink=="file" else 0xffffffff)
                row["public_mux_" + sink] = len(outputs[0])
            rows.append(row)

    data = bytes(range(256))*40
    annotations = [b"", b"TiTlE=first\nARTIST=one\nJunk=a\nTRACK=42\nTITLE=last\x00Album=ignored",
                   b"title=stream without delimiter", b"genre=M=G\nartist=\nALBUM=done\x00\xff",
                   b"x"*4088+b"=unused\nTitle="+b"v"*5000+b"\nTRAck=99\0",
                   b"\0title=ignored\n", b"odd\nkey=unknown\ntitle=A\nTITLE=B\n"]
    header_rows = []
    corpus = [("annotations-"+str(i),au(3,8000,1,data,note)) for i,note in enumerate(annotations)]
    for tag in (1,2,3,4,5,6,7,23,24,25,26,27,0x37323632,0,9,0xffffffff):
        corpus.append((f"tag-{tag}",au(tag,8000,1,data)))
    corpus += [(name,au(3,rate,ch,data,size=size,offset=offset)) for name,rate,ch,size,offset in (
        ("zero-size",8000,1,0,24),("size-short",8000,2,3,24),("size-long",8000,1,0x7fffffff,24),
        ("unknown-size",8000,2,0xffffffff,24),("invalid-size",8000,1,0x80000000,24),
        ("zero-channels",44100,0,16,24),("channel-limit",44100,0x7fffffff//2048,16,24),
        ("zero-rate",0,1,16,24),("huge-rate",0x80000000,1,16,24),("rate-max",0x7fffffff,2,16,24),
        ("offset-low",8000,1,16,7),("offset-signed",8000,1,16,0x80000000))]
    corpus += [("truncated-note",au(3,8000,1,b"abcdef",offset=144)),("truncated-prefix",b".snd\0\0\0\x18"),
               ("bad-magic",b"broken"*4)]
    for label, value in corpus:
        path=work/(label+".au");path.write_bytes(value)
        result={}
        for sink in ("file","pipe"):
            target = path if sink=="file" else "pipe:0"
            inp = None if sink=="file" else value
            api = [run([c,"read",target],inp,ok=False) for c in clients.values()]
            assert (api[0].returncode,api[0].stderr,api[0].stdout)==(api[1].returncode,api[1].stderr,api[1].stdout), (label,sink,api[0].stderr[:180],api[1].stderr[:180])
            probes = [probe(t/"ffprobe",target,inp,True) for t in arms.values()]
            assert probes[0]==probes[1], (label,sink)
            obj=probes[0][1]
            result[sink]=dict(public_open=api[0].stderr.decode().splitlines()[0],
                              probe_status=probes[0][0],tags=obj.get("format",{}).get("tags",{}),
                              audio_payload_bytes=len(api[0].stdout))
        header_rows.append(dict(name=label,**result))
    trailer = []
    for size in (0x7ffffffe, 0x7fffffff, 0x80000000):
        fields = []
        for c in clients.values():
            dest = work / "sparse.au"
            run([c, "write", dest, raw, "pcm_s16be", 8000, 1], env=os.environ | {"AU_SPARSE_END": str(size)})
            assert dest.stat().st_size == size
            with dest.open("rb") as f:
                fields.append(packet_fields(f.read(24)))
        assert fields[0] == fields[1]
        assert fields[0][2] == (size - fields[0][1] if size < 0x7fffffff else 0xffffffff)
        trailer.append(dict(file_size=size, header_bytes=fields[0][1], data_size=fields[0][2]))
    return rows,header_rows,trailer


def adpcm(arms, work):
    rows = []
    for encoder, rate, tag, bitrate in (("g726le", 8000, 23, 32000), ("g722", 16000, 24, 64000)):
        raw = random.Random(rate).randbytes(2 * (rate + 67))
        for sink in ("file", "pipe"):
            output = work / (encoder + ".au") if sink == "file" else "pipe:1"
            files, pcm = [], []
            for target in arms.values():
                p = run([target / "ffmpeg", "-v", "error", "-nostdin", "-f", "s16le", "-ar", rate, "-ac", 1,
                         "-i", "pipe:0", "-c:a", encoder, "-b:a", bitrate, "-flags", "+bitexact", "-f", "au", "-y", output], raw)
                data = output.read_bytes() if sink == "file" else p.stdout
                assert packet_fields(data)[3] == tag
                files.append(data)
                pcm.append(run([target / "ffmpeg", "-v", "error", "-f", "au", "-i", "pipe:0",
                                "-f", "s16le", "pipe:1"], data).stdout)
            assert files[0] == files[1] and pcm[0] == pcm[1] and len(pcm[0]) >= len(raw)
            rows.append(dict(encoder=encoder, wire_tag=tag, sink=sink, bytes=len(data), decoded_pcm_bytes=len(pcm[0])))
    return rows


def transcodes(arms, work):
    rate, ch = 16000, 2
    samples = [((i * 173 + c * 9091) % 65536) - 32768 for i in range(10031) for c in range(ch)]
    source = struct.pack("<" + str(len(samples)) + "h", *samples)
    rows = []
    for codec, word in (("pcm_s16be", "h"), ("pcm_mulaw", None), ("pcm_f32be", "f"), ("pcm_f64be", "d")):
        expected = None
        if word:
            values = samples if word == "h" else [x / 32768.0 for x in samples]
            expected = struct.pack(">" + str(len(values)) + word, *values)
        for sink in ("file", "pipe"):
            path = work / (codec + ".au") if sink == "file" else "pipe:1"
            outputs, decoded = [], []
            for target in arms.values():
                exe = target / "ffmpeg"
                p = run([exe, "-v", "error", "-f", "s16le", "-ar", rate, "-ac", ch, "-i", "pipe:0",
                         "-flags", "+bitexact", "-c:a", codec, "-metadata", "Title=conversion", "-f", "au", "-y", path], source)
                data = path.read_bytes() if sink == "file" else p.stdout
                outputs.append(data)
                if expected is not None:
                    assert data[packet_fields(data)[1]:] == expected
                decoded.append(run([exe, "-v", "error", "-f", "au", "-i", "pipe:0", "-c:a", "pcm_s16le",
                                    "-f", "s16le", "pipe:1"], data).stdout)
            assert outputs[0] == outputs[1] and decoded[0] == decoded[1] and len(decoded[0]) == len(source)
            assert (decoded[0] == source) == (expected is not None)
            rows.append(dict(codec=codec, sink=sink, samples_per_channel=len(samples)//ch, bytes=len(data),
                             decoded_s16le_bytes=len(decoded[0]), input_pcm_preserved=decoded[0] == source))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    arms = {"stock": args.stock.resolve(), "surface": args.candidate.resolve()}
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    callbacks = []
    for arm, build in arms.items():
        exe = out / (arm + "-callbacks")
        client(build, "callbacks.c", exe)
        trace = run([exe]).stdout
        (out / (arm + "-callbacks.bin")).write_bytes(trace)
        callbacks.append(trace)
    assert callbacks[0] == callbacks[1], "registered callback trace differs"
    rows, fields, trailers = exercise(arms, out)
    compressed, converted = adpcm(arms, out), transcodes(arms, out)
    report = dict(roundtrips=rows, headers=fields, sparse_trailers=trailers, adpcm=compressed,
                  transcodes=converted, callback_trace_bytes=len(callbacks[0]))
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(rows)} round trips, {len(fields)} header cases on files and pipes, "
          f"{len(trailers)} sparse trailers, {len(compressed)} ADPCM and {len(converted)} PCM transcodes; "
          f"{len(callbacks[0])} exact bytes of registered probe, allocation and AVIO traces")


if __name__ == "__main__":
    main()
