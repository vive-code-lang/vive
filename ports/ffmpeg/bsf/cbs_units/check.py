"""Compare public FFmpeg BSF registrations, packet custody, payloads and diagnostics."""
import argparse
import errno
import filecmp
import re
import shlex
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link


def compile_client(build, destination):
    if (build / "ffprobe").exists():
        link = client_link(build)
        link[link.index("ffprobe_g")] = str(destination)
    else:
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        link = [config["CC"], "-o", str(destination), "libavcodec/libavcodec.a", "libavutil/libavutil.a"]
        for key in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
            link.extend(shlex.split(config[key]))
    link[1:1] = ["-UNDEBUG", "-O2", "-I.", "-Isrc", str(HERE / "client.c")]
    subprocess.run(link, cwd=build, check=True)


def fixtures(out):
    data = (PORT / "results/h264-idct/streams/baseline.h264").read_bytes()
    nals = [b"\x00\x00\x00\x01" + nal for nal in re.split(b"\x00\x00\x00?\x01", data) if nal]

    def first(kind):
        return next(nal for nal in nals if nal[4] & 31 == kind)

    sps, pps = first(7)[4:], first(8)[4:]
    extra = first(7) + first(8)
    avcc = (bytes((1, *sps[1:4], 255, 225)) + len(sps).to_bytes(2, "big") + sps +
            bytes((1,)) + len(pps).to_bytes(2, "big") + pps)
    contents = {
        "extra": extra, "idr": first(5), "slice": first(1),
        "sample": extra + first(6) + first(5), "bad": b"\xff\x19\xaa",
        "avcc": avcc, "bad-length": bytes.fromhex("00 00 10 00 65 ff ff"),
        "bad-pps": bytes.fromhex("00 00 01 68 00 80"),
        "av1": bytes.fromhex("12 00 7a 01 80"),  # temporal delimiter and padding
        "vvc": bytes.fromhex("00 00 01 00 a1 08 00 00 01 00 a9 80"),  # AUD, EOS
    }
    for name, payload in contents.items():
        (out / name).write_bytes(payload)
    return {name: str(out / name) for name in contents}


def cases(files):
    units, trace, pps = "filter_units", "trace_headers", "h264_redundant_pps"

    def case(name, bsf, codec="h264", *, options=("-", "-", "-", "-"),
             extra="-", packet="sample", side="-", later="slice", init=0, receive=0):
        paths = [files.get(item, item) for item in (extra, packet, side, later)]
        return name, [bsf, codec, *options, *paths], init, receive

    yield case("passthrough", units, packet="bad")
    for name, values in (("pass", ("7-8", "-")), ("remove", ("-", "06|0x8")),
                         ("descending", ("8-7", "-")), ("joined", ("7+8", "-")),
                         ("negative", ("-1|5", "-")), ("duplicate", ("7|7|8|", "-")),
                         ("chained-range", ("5-7-8", "-"))):
        yield case(name, units, options=(*values, "-", "-"))
    for name, values in (("empty-list", ("", "-")), ("drop-all", ("255", "-"))):
        yield case(name, units, options=(*values, "-", "-"), receive="again")
    for name, values in (("exclusive", ("7", "8")), ("invalid-option", ("junk", "-")),
                         ("bad-range", ("-", "1-")), ("bad-delimiter", ("7||8", "-"))):
        yield case(name, units, options=(*values, "-", "-"), init="error")
    yield case("frame-classification", units, options=("-", "-", "nonkey", "keep_non_vcl"))
    yield case("drop-frames", units, options=("-", "-", "all", "-"), receive="again")
    yield case("rewrite-extra", units, options=("7", "-", "-", "-"), extra="extra")
    yield case("invalid-extra", units, options=("7", "-", "-", "-"), extra="bad", init="error")
    yield case("no-units", units, options=("7", "-", "-", "-"), packet="bad", receive="again")
    yield case("invalid-avcc-length", units, options=("7", "-", "-", "-"), extra="avcc",
               packet="bad-length", receive="error")
    yield case("parse-error-recovery", units, options=("-", "-", "default", "-"),
               packet="bad-pps", receive="error", later="sample")
    for codec, kind, payload in (("h264", "7", "sample"), ("av1", "2", "av1"), ("vvc", "20", "vvc")):
        later = "slice" if codec == "h264" else payload
        yield case(f"{codec}-units", units, codec, options=(kind, "-", "-", "-"), packet=payload, later=later)
        yield case(f"{codec}-trace", trace, codec, packet=payload, later=later)
    for bsf in (trace, pps):
        yield case(f"{bsf}-extra", bsf, extra="extra", packet="idr")
        yield case(f"{bsf}-side", bsf, side="extra", packet="idr")
        yield case(f"{bsf}-invalid-side", bsf, side="bad", receive="error", later="sample")
        yield case(f"{bsf}-invalid-extra", bsf, extra="bad", init="error")
        yield case(f"{bsf}-malformed-recovery", bsf, packet="bad-pps", later="sample", receive="error")
    yield case("pps-packet", pps)


def observe(client, args, trace, init, receive):
    with trace.open("wb") as stream:
        subprocess.run([client, *args], stdout=stream, check=True)
    data = trace.read_bytes()
    initial = int(re.search(rb"^init (-?\d+)$", data, re.M)[1])
    if init == "error":
        assert initial < 0, (trace, initial)
        return
    assert initial == init, (trace, initial)
    result = int(re.search(rb"^receive (-?\d+)", data, re.M)[1])
    if receive == "error":
        assert result < 0 and result != -errno.EAGAIN, (trace, result)
    elif receive == "again":
        assert result == -errno.EAGAIN, (trace, result)
    else:
        assert result == receive, (trace, result)
    sent = data.count(b"\nsend ")
    assert data.endswith(f"closed frees={sent},{sent}\n".encode()), trace


def reparse_pps(client):
    root = client.parent
    packets = re.findall(rb"^packet \d+ ([0-9a-f]+)$", (root / "pps-packet.trace").read_bytes(), re.M)
    key, dependent = root / "rewritten-idr.h264", root / "rewritten-slice.h264"
    for path, packet in zip((key, dependent), packets[:2], strict=True):
        path.write_bytes(bytes.fromhex(packet.decode()))
    trace = root / "reparsed-pps.trace"
    observe(client, ["trace_headers", "h264", "-", "-", "-", "-", "-", key, "-", dependent], trace, 0, 0)
    original = (root / "h264-trace.trace").read_bytes()
    changed = trace.read_bytes()
    for field, before, after in (("weighted_pred_flag", [0], [1]), ("pic_init_qp_minus26", [-3], [0]),
                                 ("slice_qp_delta", [5, 5, 5], [2, 2, 2])):
        pattern = field.encode() + rb"[^\n]*= (-?\d+)"
        assert [int(x) for x in re.findall(pattern, original)] == before, (trace, field)
        assert [int(x) for x in re.findall(pattern, changed)] == after, (trace, field)
    return trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    files = fixtures(work)
    clients = []
    for name in ("stock", "vive"):
        target = work / name
        target.mkdir(exist_ok=True)
        client = target / "client"
        compile_client(getattr(args, name).resolve(), client)
        clients.append(client)
    count = size = 0
    for name, arguments, init, receive in cases(files):
        traces = [client.parent / (name + ".trace") for client in clients]
        for client, trace_file in zip(clients, traces):
            observe(client, arguments, trace_file, init, receive)
        if not filecmp.cmp(*traces, shallow=False):
            raise SystemExit(f"{name} differs: {traces[0]} and {traces[1]}")
        count += 1
        size += traces[0].stat().st_size
    reparsed = [reparse_pps(client) for client in clients]
    if not filecmp.cmp(*reparsed, shallow=False):
        raise SystemExit(f"rewritten H.264 differs: {reparsed[0]} and {reparsed[1]}")
    print(f"{count + 1} public BSF scenarios matched "
          f"({size + reparsed[0].stat().st_size:,} bytes of packets, properties and diagnostic traces).")


if __name__ == "__main__":
    main()
