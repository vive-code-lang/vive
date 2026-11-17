"""Compare the registered DSF and WSD demuxers with an independent FFmpeg 8.1.1 build."""
import argparse
from collections import Counter
import os
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from wsd import fixtures
from upstream.registered_client import link_client


def callback_cases(media):
    def record(label, raw, seek=1, quantum=7, action=0, mark=0xffffffff, value=0, packets=3):
        fmt, name = label
        return (fmt, name, seek, quantum, action, mark, value), (
            struct.pack("<8I", fmt == "wsd", len(raw), seek, quantum, action, mark, value, packets) + raw)
    for fmt, name, width in (("dsf", "tail-17", 13), ("wsd", "stereo", 46)):
        raw = media[fmt, name][0]
        yield record((fmt, "signature"), raw[:width], packets=0xffffffff)
        yield record((fmt, "stream-allocation"), raw, action=2, mark=0xffffffff, value=1)
    for label, (raw, _) in media.items():
        for seek, quantum in ((0, 17), (1, 7), (1, 33)):
            yield record(label, raw, seek, quantum)
    for fmt, name in (("dsf", "tail-17"), ("dsf", "id3-picture-chapter"), ("wsd", "tags"),
                      ("wsd", "old"), ("wsd", "new-offset")):
        raw = media[fmt, name][0]
        marks = ((5, 15, 26, 37, 48, 56, 60, 64, 72, 76, 82, 94, 108, 124, 126)
                 if fmt == "dsf" else (1, 9, 24, 34, 40, 44, 48, 70, 128, 272, 990, 2010, 2064))
        for mark in marks:
            for seek in (0, 1):
                for action in (1, 2, 3, 4, 5):
                    yield record((fmt, name), raw, seek, 3, action, mark, 32)


def callback_check(stock, candidate, out, objects, format_name=None):
    clients = [link_client(stock, HERE/"api.c", out/"stock-api"),
               link_client(stock if objects else candidate, HERE/"api.c", out/"checked-api", objects)]
    rows = [(label, wire) for label, wire in callback_cases(fixtures.cases())
            if not format_name or label[0] == format_name]
    data = b"".join(wire for _, wire in rows)
    traces = []
    for client in clients:
        with tempfile.TemporaryFile() as stream, tempfile.TemporaryFile() as log:
            stream.write(data)
            stream.seek(0)
            subprocess.run([client], stdin=stream, stdout=log, check=True)
            log.seek(0)
            traces.append(log.read().split(b"case ")[1:])
    assert all(len(arm) == len(rows) for arm in traces)
    bad = Counter()
    first = None
    for (label, _), original, selected in zip(rows, *traces, strict=True):
        if original != selected:
            bad[label[0], label[4]] += 1
            if first is None:
                first = label
            key = f"{label[0]}-action-{label[4]}"
            if bad[label[0], label[4]] == 1:
                (out/(key+".stock")).write_bytes(original)
                (out/(key+".checked")).write_bytes(selected)
                (out/(key+".case")).write_text(repr(label)+"\n")
    if bad:
        raise ValueError((first, dict(bad), out))
    probes = sum((n + 1) * (8 * n + 1) for (fmt, name, *rest), wire in rows if name == "signature"
                 for n in [len(wire) - struct.calcsize("<8I")])
    return dict(histories=len(rows), probe_scores=probes, trace_bytes=sum(map(len, traces[0])) + 5 * len(rows))


def run(app, arguments, raw=None):
    with tempfile.TemporaryFile() as data, tempfile.TemporaryFile() as err:
        args = [app, "-v", "error", *arguments]
        if raw is not None:
            # WSD uses avio_read_partial. Fill the pipe before launch so both readers see the same fragmentation.
            read_fd, write_fd = os.pipe()
            with os.fdopen(read_fd, "rb") as read, os.fdopen(write_fd, "wb", buffering=0) as write:
                os.set_blocking(write_fd, False)
                sent = write.write(raw) or 0
                if sent == len(raw):
                    write.close()
                    proc = subprocess.run(args, stdin=read, stdout=data, stderr=err)
                else:
                    write.close()
                    proc = subprocess.run(args, input=raw, stdout=data, stderr=err)
        else:
            proc = subprocess.run(args, input=raw, stdout=data, stderr=err)
        if proc.returncode < 0:
            err.seek(0)
            raise ValueError((app, arguments, proc.returncode, err.read()[-300:]))
        data.seek(0)
        return proc.returncode, data.read()


def media_check(stock, candidate, out, vendor, format_name=None):
    apps = stock, candidate
    totals = Counter()
    def compare(label, tool, args, raw=None):
        a, b = [run(p/tool, args, raw) for p in apps]
        if a != b:
            (out/"media.stock").write_bytes(a[1])
            (out/"media.checked").write_bytes(b[1])
            raise AssertionError((label,tool,args,a[0],b[0],len(a[1]),len(b[1])))
        totals[tool] += 1
        return a
    cases = dict(fixtures.cases())
    if vendor:
        cases["dsf", "vendor"] = vendor.read_bytes(), None
    for (fmt, name), (wire, elementary) in cases.items():
        if (format_name and fmt != format_name) or (elementary is None and name != "vendor"):
            continue
        f = out/("source."+fmt)
        f.write_bytes(wire)
        for pipe in (False, True):
            path, inp = ("pipe:0", wire) if pipe else (str(f), None)
            label = fmt, name, pipe
            fields = "stream=index,codec_name,sample_rate,channels,channel_layout,time_base:stream_tags:chapter:chapter_tags:format_tags:packet=stream_index,pts,dts,duration,size,pos,flags"
            rc, data = compare(label, "ffprobe", ["-show_packets","-show_streams","-show_chapters",
                               "-show_format","-show_entries",fields,"-of","json","-i",path],inp)
            assert rc == 0 and json.loads(data)["streams"], label
            audio = ["-i", path, "-map", "0:a:0"]
            rc, packet = compare(label, "ffmpeg", [*audio,"-c:a","copy","-f","data","pipe:1"],inp)
            if elementary is not None:
                assert (rc, packet)==(0, elementary), (label,len(packet),len(elementary))
            rc, pcm = compare(label, "ffmpeg", [*audio,"-c:a","pcm_f32le","-f","f32le","pipe:1"],inp)
            if name == "vendor":
                assert rc == 0 and len(pcm) > 0
            if name in ("vendor","id3-picture-chapter","tags","stereo"):
                for timestamp in ("0.00002","0.001","1.0"):
                    compare(label,"ffmpeg",["-ss",timestamp,*audio,"-frames:a","2",
                                            "-c:a","pcm_f32le","-f","f32le","pipe:1"],inp)
    return dict(totals)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--object", type=Path, action="append", default=[])
    p.add_argument("--vendor", type=Path, help="WavPack reference DSF file")
    p.add_argument("--only", choices=("callbacks","media"))
    p.add_argument("--format", choices=("dsf","wsd"))
    a = p.parse_args()
    out=a.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    groups={}
    if a.only != "media":
        groups["callbacks"] = callback_check(a.stock.resolve(), a.candidate.resolve(), out,
                                             [x.resolve() for x in a.object], a.format)
    if a.only != "callbacks":
        groups["media"] = media_check(a.stock.resolve(), a.candidate.resolve(), out, a.vendor, a.format)
    print(json.dumps(groups))
    (out/"result.json").write_text(json.dumps(groups,indent=2)+"\n")
