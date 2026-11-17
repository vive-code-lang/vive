"""Check registered FFmpeg extradata filters, packet ownership and side-data bytes."""
import argparse
from pathlib import Path
import subprocess
import struct

HERE = Path(__file__).resolve().parent
START = b"\x00\x00\x01"


def cases():
    commands = []
    expected = []

    def check(name, codec, payload, *, filter_name="extract_extradata", option=0, key=1,
              limit=0, prior=False, out=None, side=None, owner="ref:0", error=None):
        commands.append(f"{name} {filter_name} {codec} {option} {key} {limit} {int(prior)} {payload.hex() or '-'}")
        for step in range(2):
            status = "oom" if limit and not step else error or "ok"
            if status == "ok":
                pkt = payload if out is None else out
                meta = bytes([0xee]) if prior and side is None else side or b""
                fields = (pkt.hex() or "-", meta.hex() or "-", owner)
            else:
                fields = ("-", "-", "-")
            expected.append(" ".join((name, str(step), status, *fields)))

    def unit(tag, body=b"X"):
        return START + bytes([tag]) + body

    def prefix(codec, pre, tail):
        src = pre + tail
        for remove in (0, 1):
            check(f"{codec}-prefix-{remove}", codec, src, option=remove, prior=not remove,
                  out=tail if remove else src, side=pre, owner=f"ref:{len(pre) if remove else 0}")
        check(f"{codec}-alloc", codec, src, option=1, limit=1,
              out=tail, side=pre, owner=f"ref:{len(pre)}")
        remove_cases(codec, src, len(pre))

    def remove_cases(codec, src, skip):
        for freq in range(3):
            for key in range(2):
                count = skip if freq == 1 or (freq == 0) == bool(key) else 0
                check(f"{codec}-freq-{freq}-{key}", codec, src, filter_name="remove_extra",
                      option=freq, key=key, out=src[count:], owner=f"ref:{count}", prior=True)

    for codec in ("mpeg1video", "mpeg2video"):
        prefix(codec, unit(179) + unit(181), unit(0))
        check(f"{codec}-incomplete", codec, unit(179) + unit(181), option=1)
    for codec in ("mpeg4", "cavs", "avs2", "avs3"):
        prefix(codec, unit(176) + b"\x00", unit(182))
        check(f"{codec}-picture-first", codec, unit(179) + unit(182), option=1)
    prefix("vc1", unit(15) + unit(14), unit(13))
    check("vc1-no-header", "vc1", unit(13) + unit(12), option=1)

    def packet(codec, names, raw, global_names):
        src = b"".join(raw[k] for k in names)
        side = b"".join(raw[k] for k in names if k in global_names)
        filtered = b"".join(raw[k] for k in names if k not in global_names)
        for remove in (0, 1):
            check(f"{codec}-ordered-{remove}", codec, src, option=remove, prior=True,
                  out=filtered if remove else src, side=side, owner="new" if remove else "ref:0")
        check(f"{codec}-unit-oom", codec, src, limit=1, option=1, side=side, out=filtered, owner="new")
        return src

    h = {name: unit(tag, b"\x88") for name, tag in
         (("sps", 0x67), ("pps", 0x68), ("sei", 6), ("pic", 0x65), ("aud", 9), ("ext", 13))}
    packet("h264", ["pic", "sps", "sei", "pps", "pic", "sps"], h, {"sps", "pps"})
    pre = h["sps"] + h["sei"] + h["aud"] + h["ext"] + h["pps"]
    remove_cases("h264", pre + b"\x00\x00" + h["sei"] + h["pic"], len(pre))
    check("h264-pps-alone", "h264", h["pps"] + h["pic"], option=1, prior=True)
    check("h264-empty-output", "h264", h["sps"], option=1, out=b"", side=h["sps"], owner="new")
    check("h264-bad-prefix", "h264", b"broken", error="invalid")
    check("h264-normalize", "h264", b"\x00" + h["sps"] + h["pic"], option=1,
          out=h["pic"], side=h["sps"], owner="new")

    for codec, tags in (("hevc", (32, 33, 34, 39, 19)), ("vvc", (14, 15, 16, 23, 8))):
        nals = {name: START + (bytes([tag << 1, 1]) if codec == "hevc" else bytes([0, tag << 3 | 1]))
                + b"\x88" for name, tag in zip(("vps", "sps", "pps", "sei", "pic"), tags)}
        packet(codec, ["pic", "vps", "sei", "sps", "pps", "pic", "vps"], nals, {"vps", "sps", "pps"})
        frame = nals["sps"] + nals["pic"]
        if codec == "hevc":
            check("hevc-missing-vps", codec, frame, option=1, prior=True)
            pre = nals["vps"] + nals["sps"] + nals["sei"] + nals["pps"]
            remove_cases(codec, pre + b"\x00" + nals["sei"], len(pre))
        else:
            check("vvc-optional-vps", codec, frame, option=1, out=nals["pic"], side=nals["sps"], owner="new")
            remove_cases(codec, frame, 0)

    obus = {name: bytes.fromhex(value) for name, value in
            dict(seq="0a020180", md1="2a020180", md2="2a03028000", md3="2a020380", pic="320137",
                 delim="1200", mlong="2a03810080").items()}
    packet("av1", ["delim", "md2", "pic", "seq", "md3", "mlong", "md1", "seq"], obus,
           {"seq", "md1", "md2", "mlong"})
    pre = obus["delim"] + obus["seq"] + obus["md3"]
    remove_cases("av1", pre + obus["pic"] + b"\xff", len(pre))
    check("av1-no-sequence", "av1", obus["md2"] + obus["pic"], option=1)
    check("av1-bad-after-frame", "av1", obus["pic"] + b"\xff", option=1, error="invalid")
    check("av1-skip-invalid-obu", "av1", b"\x0a\x01\x80" + obus["seq"] + obus["pic"],
          option=1, side=obus["seq"], out=obus["pic"], owner="new")
    check("av1-only-sequence", "av1", obus["seq"], option=1, side=obus["seq"], out=b"", owner="new")

    def lcevc(tag, blocks):
        return START + bytes([0x40 | tag << 1, 0]) + blocks + b"\x80"

    config = bytes.fromhex("206121ab2545")
    picture = bytes.fromhex("2255")
    escaped = bytes.fromhex("6100000302")
    long_size = bytes.fromhex("e000")
    raw = lcevc(29, config[:2] + picture + config[2:] + long_size)
    other = lcevc(1, b"\x20\x44")
    second = lcevc(28, escaped)
    src = raw + other + second
    side = lcevc(29, config + long_size) + second
    body = lcevc(29, picture) + other + lcevc(28, b"")
    for remove in (0, 1):
        check(f"lcevc-escaped-{remove}", "lcevc", src, option=remove, side=side, prior=True,
              out=body if remove else src, owner="new" if remove else "ref:0")
    check("lcevc-picture-only", "lcevc", lcevc(29, picture), option=1)
    check("lcevc-missing-config", "lcevc", raw + lcevc(29, picture), option=1, error="invalid")
    check("lcevc-unknown-size", "lcevc", raw + lcevc(29, b"\xc3"), error="unsupported")
    check("lcevc-truncated", "lcevc", raw + lcevc(29, b"\xa1"), option=1, error="invalid")
    check("lcevc-all-invalid", "lcevc", lcevc(29, b"\xa1"), option=1, prior=True)
    remove_cases("lcevc", src, 0)
    remove_cases("aac", unit(179) + unit(0), 0)
    # A warm parser and a populated side-data array let the staged buffers
    # allocate successfully while av_packet_add_side_data fails to grow it.
    check("mpeg4-attach-oom", "mpeg4", unit(176) + unit(182), limit=96, option=1,
          out=unit(182), side=unit(176), owner=f"ref:{len(unit(176))}")
    check("h264-attach-oom", "h264", h["sps"] + h["pic"], limit=96, option=1,
          out=h["pic"], side=h["sps"], owner="new")
    check("av1-attach-oom", "av1", obus["seq"] + obus["pic"], limit=96, option=1,
          out=obus["pic"], side=obus["seq"], owner="new")

    studies = HERE.parents[3] / "benchmarks/studies/ffmpeg"
    ivf = (studies / "reservation_products/formats/av1/r210-source.ivf").read_bytes()
    size = struct.unpack_from("<I", ivf, 32)[0]
    frame = ivf[44:44 + size]
    assert frame[:4] == bytes.fromhex("12000a0b") and frame[15] == 0x32
    check("av1-retained-ivf", "av1", frame, option=1, side=frame[2:15],
          out=frame[:2] + frame[15:], owner="new")

    stream = (studies / "h264_intra/fixtures/intra16-8.h264").read_bytes()
    # Take the first access unit, up to the next four-byte SPS prefix. The
    # first access unit contains SPS, PPS, SEI and IDR in that order.
    next_sps = stream.index(bytes.fromhex("0000000167"), 5)
    au = stream[:next_sps]
    units = [u for u in au.split(START) if len(u) > 1]
    assert [u[0] & 31 for u in units] == [7, 8, 6, 5]
    check("h264-retained-annexb", "h264", au, option=1,
          side=b"".join(START + u for u in units[:2]),
          out=b"".join(START + u for u in units[2:]), owner="new")
    return commands, expected


def verify(build, work, commands, expected):
    exe = work / "client"
    rule = ('include ffbuild/config.mak\nclient:\n'
            '\t$(CC) $(LDFLAGS) -I. -Isrc "$(CLIENT)" -o "$(EXE)" '
            'libavcodec/libavcodec.a libavutil/libavutil.a '
            '$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS)\n')
    subprocess.run(["make", "-sf", "-", "client", f"CLIENT={HERE / 'client.c'}", f"EXE={exe}"],
                   cwd=build, input=rule, text=True, check=True)
    result = subprocess.run([exe], input="\n".join(commands) + "\n", text=True, stdout=subprocess.PIPE)
    (work / "trace.txt").write_text(result.stdout)
    result.check_returncode()
    actual = result.stdout.splitlines()
    if actual != expected:
        mismatches = [f"expected {w}\n  actual {a}" for w, a in zip(expected, actual) if a != w]
        raise ValueError(f"{len(actual)} reports, {len(expected)} expected\n" + "\n".join(mismatches[:10]))
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    opts = parser.parse_args()
    commands, expected = cases()
    traces = []
    for name, build in (("stock", opts.stock), ("vive", opts.vive)):
        work = opts.work.resolve() / name
        work.mkdir(parents=True, exist_ok=True)
        traces.append(verify(build, work, commands, expected))
    assert traces[0] == traces[1]
    print(f"{len(commands)} registered contexts, {len(expected)} packet observations per build")


if __name__ == "__main__":
    main()
