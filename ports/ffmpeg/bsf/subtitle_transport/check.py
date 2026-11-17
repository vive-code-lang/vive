"""Compare the three registered subtitle BSFs in stock and Vive FFmpeg builds."""
import argparse
import errno
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.subtitle_transport.build import DECODE, ENCODE, FILTERS, PGS
from upstream.avclient import client_link

INVALID = -int.from_bytes(b"INDA", "little")
EOF = -int.from_bytes(b"EOF ", "little")
UNSUPPORTED = -int.from_bytes(b"PAWE", "little")
AGAIN = -errno.EAGAIN


def link(build, exe):
    if (build / "ffprobe").is_file():
        args = client_link(build)
        args[args.index("ffprobe_g")] = str(exe)
        subprocess.run([args[0], "-I.", "-Isrc", HERE / "client.c", *args[1:]], cwd=build, check=True)
    else:
        rule = ("include ffbuild/config.mak\nclient:\n"
                "\t$(CC) $(LDFLAGS) -I. -Isrc \"$(CLIENT)\" -o \"$(EXE)\" "
                "libavcodec/libavcodec.a libavutil/libavutil.a "
                "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS)\n")
        subprocess.run(["make", "-sf", "-", "client", f"CLIENT={HERE / 'client.c'}", f"EXE={exe}"],
                       cwd=build, input=rule, text=True, check=True)


def entry(payload, *, field=1, kind=4, samples=None, elements=1):
    if samples is None:
        samples = len(payload)
    body = payload + bytes(-len(payload) % 4)
    return struct.pack(">HBBHII", 9, field, kind, samples, len(body), elements) + body


def cdp(section, did=0x61, sdid=1):
    data = bytes.fromhex("9669004f430000") + section
    return bytes([did, sdid, len(data)]) + data


def cases():
    commands, expected, leaks = [], [], set()
    sequence = 0

    def send(payload, result=None, *, leak=False, hold=False, large_side=False):
        nonlocal sequence
        sequence += 1
        commands.append(f"S {sequence} {payload.hex()}" + (" 512" if large_side else ""))
        if result is not None:
            recv(result, "H" if hold else "R")
        if leak:
            leaks.add(sequence)
        return sequence

    def recv(result, op="R"):
        commands.append(op)
        expected.append(result)

    enc, dec, pgs = FILTERS
    rates = ["24000/1001", "24", "25", "30000/1001", "30", "50", "60000/1001", "60"]
    for n, rate in enumerate(rates):
        coding = (4, 5, 6, 10, 11, 12)[n % 6]
        field = (1, 2, 3, 4, 17, 18, 19, 20)[n]
        commands.append(f"O {enc} cdp_frame_rate={rate}:sample_coding={coding}:"
                        f"wrapping_type={field}:line_number={n*8600}:initial_cdp_sequence_cntr=65535")
        recv(AGAIN)
        for size in (0, 1, 2, 3, 6, 92, 93, 94, 96, 239, 240, 241, 243, 900):
            send(bytes((i*13+size) & 255 for i in range(size)), 0)
        commands.append("F")
        send(b"\x01\xfe\xa5", 0)
        commands.append("D")
        recv(EOF)
        commands.append("C")
    for opts in ("sample_coding=1", "sample_coding=7", "sample_coding=255", "cdp_frame_rate=48",
                 "wrapping_type=255"):
        commands += [f"O {enc} {opts}", "C"]
    # Output allocation fails after the sequence number has advanced.
    commands.append(f"O {enc}")
    send(bytes(range(240)))
    recv(-errno.ENOMEM, "R 150")
    send(b"123", 0)
    send(b"456", large_side=True)
    recv(-errno.ENOMEM, "R 150")
    send(b"789", 0)
    commands.append("C")

    commands.append(f"O {enc},{dec}")
    for count in (1, 20, 31, 32, 33, 80, 81):
        send(bytes.fromhex("010203") * count, 0)
    commands.append("D")
    recv(EOF)
    commands.append("C")

    commands.append(f"O {dec}")
    group = lambda *entries: struct.pack(">H", len(entries)) + b"".join(entries)
    good = cdp(bytes.fromhex("72e2fc8080fd9192"))
    timecode = cdp(bytes.fromhex("710000000072e1fc8080"))
    for data, result in ((b"", INVALID), (b"\0", INVALID), (b"\0\1", INVALID),
                         (group(), AGAIN), (group()+b"extras", AGAIN),
                         (group(entry(cdp(b"\x72\xe0"))), 0),
                         (group(entry(good)), 0), (group(entry(timecode)), 0),
                         (group(entry(cdp(b"\x74")), entry(timecode), entry(good)), 0),
                         (group(entry(cdp(b"\x72", did=2)), entry(good)), 0),
                         (group(entry(cdp(b"\x72", sdid=2))), AGAIN),
                         (group(entry(cdp(b"\x71\x00"))), AGAIN),
                         (group(entry(cdp(b"\x72"))), INVALID),
                         (group(entry(cdp(b"\x72\xe3\xff"))), INVALID),
                         (group(entry(b"\x61\x01\x00")), INVALID),
                         (group(entry(b"\x61\x01\x02\x66\x99")), INVALID),
                         (group(entry(b"\x61\x01\xff")), INVALID),
                         (group(entry(b"\x61\x01", samples=2)), INVALID),
                         (group(entry(bytes(16), kind=8, samples=9)), UNSUPPORTED)):
        send(data, result)
    send(group(entry(good)), large_side=True)
    recv(-errno.ENOMEM, "R 150")
    send(group(entry(good)), 0)
    for size in range(2, len(good)):
        send(group(entry(good[:size])), INVALID)
    for coding in (4, 5, 6, 10, 11, 12):
        for field in (1, 2, 3, 4, 17, 18, 19, 20):
            send(group(entry(good, field=field, kind=coding)), 0)
    # Upstream skips cleanup when the ANC iterator itself rejects an entry.
    for bad in (b"x", entry(good, field=0), entry(good, field=16), entry(good, kind=3),
                entry(good, kind=13), entry(good, samples=260), entry(good, samples=250),
                entry(good, elements=2), entry(good)[:-1], entry(bytes(352))):
        send(group(bad), INVALID, leak=True)
    recv(AGAIN)
    commands.append("D")
    recv(EOF)
    commands.append("C")

    segments = lambda *pairs: b"".join(bytes([t]) + len(data).to_bytes(2, "big") + data for t, data in pairs)
    end = segments((0x80, b""))
    obj = segments((0x15, b"abc"))
    pres = lambda flag: segments((0x16, bytes(7) + bytes([flag])))
    commands.append(f"O {pgs}")
    recv(AGAIN)
    send(b"", AGAIN)
    for state in (0, 0x40, 0x80, 0xc0):
        send(pres(state) + obj + end, 0)
        send(pres(state), AGAIN)
        send(obj, AGAIN)
        send(end, 0)
    send(end, 0)
    send(obj + end + pres(0x40) + end, 0)
    recv(0)
    recv(AGAIN)
    for invalid in (b"\x16", b"\x16\x00", b"\x16\x00\x10\x03",
                    segments((0x16,b"1234")), pres(0x40)+pres(0)):
        send(invalid, 0)
    pending = send(pres(0x80), AGAIN)
    commands += [f"L {pending}", "F", f"L {pending}"]
    recv(AGAIN)
    send(obj, AGAIN)
    commands.append("D")
    recv(0)
    recv(EOF)
    commands.append("F")
    held = send(pres(0) + end, 0, hold=True)
    commands += [f"L {held}", "C", f"L {held}", "U", f"L {held}"]
    commands.append(f"O {pgs}")
    send(obj)
    recv(-errno.ENOMEM, "R 1")
    send(pres(0x40) + end, 0)
    send(pres(0), large_side=True)
    recv(-errno.ENOMEM, "R 150")
    send(obj)
    send(end)  # A full input slot refuses the second packet and leaves it owned by the caller.
    recv(AGAIN)
    commands.append("C")
    return "\n".join(commands) + "\n", expected, leaks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build", "vive-build", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    script, expected, leaks = cases()
    traces = []
    for name, build in (("stock", args.stock_build.resolve()), ("vive", args.vive_build.resolve())):
        exe = out / f"client-{name}"
        link(build, exe)
        for unit, roots in zip(FILTERS, (ENCODE, DECODE, PGS)):
            symbols = subprocess.check_output(["nm", "-u", build / f"libavcodec/bsf/{unit}.o"], text=True)
            observed = {r.split()[-1].lstrip("_") for r in symbols.splitlines() if r.split()}
            assert {s for s in observed if s.startswith("vive_")} == (
                {"vive_" + root for root in roots} if name == "vive" else set())
        result = subprocess.run([exe], input=script, text=True, capture_output=True, check=True)
        (out / f"{name}.trace").write_text(result.stdout)
        assert not result.stderr, result.stderr
        rows = result.stdout.splitlines()
        receive = [int(r.split()[1]) for r in rows if r.startswith("receive ")]
        for n, (actual, want) in enumerate(zip(receive, expected)):
            assert actual == want, (name, n, actual, want)
        assert len(receive) == len(expected)
        for r in rows:
            if r.startswith("final "):
                _, owner, data, props = r.split()
                wanted = "0" if name == "stock" and int(owner) in leaks else "1"
                assert data == props == wanted, (name, r, wanted)
        traces.append([r for r in rows if not r.startswith("final ")])
    assert traces[0] == traces[1], next(((a,b) for a,b in zip(*traces) if a != b), "different lengths")
    print(f"{len(expected)} receive results, {sum(r.startswith('packet ') for r in traces[0])} packet records, "
          f"public status, options, diagnostics and bytes matched; {len(leaks)} upstream iterator-error leaks released by Vive")


if __name__ == "__main__":
    main()
