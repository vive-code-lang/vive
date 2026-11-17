"""Exercise the registered LATM muxer through its public AVFormat and AVIO APIs."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link
from aac.containers.latm_mux.wire import als_units

ROOTS = {"vive_latm_mux_header", "vive_latm_mux_packet", "vive_latm_mux_filter"}


def padded(bits):
    size = (len(bits) + 7) // 8
    return int(bits.ljust(size * 8, "0"), 2).to_bytes(size, "big")


def object_type(value):
    return f"{value:05b}" if value < 32 else "11111" + f"{value - 32:06b}"


def rate(index):
    return f"{index:04b}" if index != 15 else "1111" + f"{44100:024b}"


def asc(obj=2, freq=3, channels=2, ga=0):
    return padded(object_type(obj) + rate(freq) + f"{channels:04b}{ga:03b}")


def als(wrapped=False):
    desc = object_type(36) + rate(3) + "0010"
    if wrapped:
        desc = object_type(5) + rate(3) + "0010" + rate(3) + object_type(36)
    raw = b"ALS\0" + (48000).to_bytes(4, "big") + (1024).to_bytes(4, "big") + bytes([0, 1])
    return padded(desc + "00000" + "".join(f"{b:08b}" for b in raw))


def payload(n, first=0x17):
    return bytes([first] + [(i * 31 + 17) & 255 for i in range(1, n)]) if n else b""


def case(config, packets, codec="aac", interval=-1, direct=1, refuse=0, raw=0):
    def text(data):
        return data.hex() or "-"
    return [f"I {codec} {text(config)} {interval} {direct} {refuse} {raw}",
            *(f"P {text(data)} {text(side)} {deny}" for data, side, deny in packets), "T"]


def vectors():
    cfg = asc()
    seq = [(payload(i), b"", 0) for i in (0, 1, 17, 254, 255, 256, 510, 512)]
    yield from (case(asc(o, r, c, g), [(payload(17), b"", 0)]) for o, r, c, g in
                itertools.product((1, 2, 3, 4, 5, 6, 17, 29, 36, 39), (0, 3, 12, 13, 15),
                                  (0, 1, 2, 7, 15), (0, 7)))
    # Front, side, back, LFE, associated and coupling elements, three
    # mixdowns and a counted comment from the ADTS/PCE conformance vector.
    program = bytes.fromhex("954845233af0d95f1e0c0d756e616c69676e656420504345")
    for interval in (1, 2, 20):
        yield case(asc(2, 4, 0) + program, seq, interval=interval)
    for mod, direct, raw in itertools.product((-1, 0, 1, 2, 3, 20, 65535, 65536), (0, 1), (0, 1)):
        yield case(cfg, seq * 3, interval=mod, direct=direct, raw=raw)
    for n, raw in itertools.product((*range(8113, 8194), 8255), (0, 1)):
        yield case(cfg, [(payload(n, 0x81), b"", 0), (payload(11), b"", 0)], interval=2, raw=raw)
    for tag, raw in itertools.product((0, 0x80, 0x81, 0x83, 0x9d, 0x9f, 0xa1, 0xff), (0, 1)):
        yield case(cfg, [(payload(n, tag), b"", 0) for n in (1, 2, 254, 255, 256, 510, 511)], raw=raw)
    for first, deny, raw in itertools.product((b"", cfg, b"\xff", cfg.ljust(1024, b"\0"),
                                              cfg.ljust(1025, b"\0")), (0, 1), (0, 1)):
        yield case(b"", [(payload(7), first, deny), (payload(11), cfg, 0), (payload(17), asc(3), 0)], raw=raw)
    for k, extra, data, raw in itertools.product(("aac", "loas", "als", "other"), (cfg, b"", b"\xff" * 1025),
                                                 (b"", b"\x56\xe0", b"\x56\xe0\x00", b"\x56\xe0\x03xyz",
                                                  b"\x56\xe0\x04xyz"), (0, 1)):
        yield case(extra, [(data, b"", 0), (b"\x56\xe0\x03xyz", b"", 0)], codec=k, raw=raw)
    for direct, refused, raw in itertools.product((0, 1), range(1, 10), (0, 1)):
        yield case(cfg, seq, direct=direct, refuse=refused, raw=raw)


def capture(exe, cases):
    rows = "".join("\n".join(row) + "\n" for row in cases)
    p = subprocess.run([exe], input=rows.encode(), capture_output=True, check=True)
    return p.stdout, p.stderr


def client(build, output, source=HERE / "api.c"):
    cmd = client_link(build)
    cmd[1:1] = ["-I", build, "-I", build / "src", source]
    cmd[cmd.index("-o") + 1] = output
    subprocess.run(cmd, cwd=build, check=True)
    return output


def verify(stock, native, checked, tmp):
    clients = []
    for build, arm in ((stock, "stock"), (native, "native"), (checked, "surface")):
        imports = subprocess.check_output(["nm", "-u", build / "libavformat/latmenc.o"], text=True).splitlines()
        actual = {s.split()[-1].lstrip("_") for s in imports if s.split()} & ROOTS
        if actual != (ROOTS if arm == "surface" else set()):
            raise ValueError(f"{arm}: unexpected LATM imports {actual}")
        clients.append(client(build, tmp / arm))

    cases = list(vectors())
    traces = [capture(c, cases) for c in clients]
    if not traces[0] == traces[1] == traces[2]:
        for i, model in enumerate(cases):
            rows = [capture(c, [model]) for c in clients]
            if not rows[0] == rows[1] == rows[2]:
                a, b = (b"\n".join(t).splitlines() for t in (rows[1], rows[2]))
                first = next(((x[:96], y[:96]) for x, y in zip(a, b) if x != y), (a[-1][:96], b[-1][:96]))
                raise ValueError(f"LATM case {i}, {model[0][:78]}: {first}")
    lines = traces[0][0].splitlines()
    print(f"{len(cases)} contexts, {sum(s.startswith(b'P ') for s in lines)} packet returns, "
          f"{sum(s.startswith(b'W ') for s in lines)} AVIO writes match in all three builds")

    # Exercise the largest legal StreamMuxConfig interval past its actual wrap.
    sequence = ["I aac " + asc().hex() + " 65535 1 0 0", *(["P 17 - 0"] * 65537), "T"]
    long_runs = [capture(exe, [sequence]) for exe in clients]
    if not long_runs[0] == long_runs[1] == long_runs[2]:
        raise ValueError("maximum StreamMuxConfig interval differs")
    wire = b"".join(bytes.fromhex(row.split()[3].decode()) for row in long_runs[0][0].splitlines()
                    if row.startswith(b"W "))
    pos = frames = 0
    configurations = []
    while pos < len(wire):
        header = int.from_bytes(wire[pos:pos + 3], "big")
        if header >> 13 != 0x2b7:
            raise ValueError(f"invalid LOAS header at {pos}")
        if not (wire[pos + 3] & 128):
            configurations.append(frames)
        frames += 1
        pos += 3 + (header & 0x1fff)
    if pos != len(wire) or frames != 65537 or configurations != [0, 65535]:
        raise ValueError(f"incorrect StreamMuxConfig cadence: {frames} packets, configs {configurations}")
    print("65,537 packets at interval 65,535 carried configuration only at 0 and 65,535")

    # The 13-bit LOAS length extends into the upper nibble of the second
    # header byte. A matching packet can arrive before any ASC is supplied.
    for length in (0, 1, 4095, 4096, 4097, 8191):
        wire = (0x56e000 | length).to_bytes(3, "big") + payload(length)
        for change in (b"", b"x"):
            frame = wire + change
            model = case(b"", [(frame, b"", 0)], raw=1)
            a, b, c = [capture(exe, [model]) for exe in clients]
            if b != c:
                raise ValueError(f"corrected LOAS length {length} differs")
            expected = b"P -" if change else b"P 0 io=0"
            if expected not in c[0] or (not change and frame.hex().encode() not in c[0]):
                raise ValueError(f"LOAS length {length} did not preserve its packet or reject a mismatch")
            if (length < 4096 or bool(change)) != (a == c):
                raise ValueError(f"unexpected original outcome at LOAS length {length}")

    config = als()
    packets = [payload(n, tag) for n, tag in zip((1, 17, 254, 255, 256, 510, 512),
                                                  (0x81, 0x83, 0x90, 0x9d, 0x9f, 0xff, 0xa1))]
    for interval in (1, 2, 20):
        model = case(config, [(data, b"", 0) for data in packets], codec="als", interval=interval)
        a, b, c = [capture(exe, [model]) for exe in clients]
        wire = b"".join(bytes.fromhex(row.split()[3].decode()) for row in c[0].splitlines()
                        if row.startswith(b"W "))
        units = list(als_units(wire, len(config)))
        if a == b or b != c or units != [(i % interval == 0, config, data) for i, data in enumerate(packets)]:
            raise ValueError(f"ALS bytes or configuration changed at interval {interval}")
    print("three ALS configuration intervals preserve full ASC and every payload byte")

    # A failed allocation leaves the parsed object type cached. Retrying
    # with AAC must validate the incoming ASC independently of the prior ALS.
    retry = case(b"", [(b"one", als(), 1), (b"two", asc(), 0)], raw=1)
    invalid = case(als(wrapped=True), [(b"three", b"", 0)])
    for model, expected in ((retry, b"P 0 io=0"), (invalid, b"I -")):
        a, b, c = [capture(exe, [model]) for exe in clients]
        if b != c or a == b or expected not in c[0]:
            raise ValueError(f"ALS configuration ownership or alignment differs: {a[0][-180:]}, {c[0][-180:]}")
    print("full LOAS length, malformed length, unaligned ALS, and retry configurations verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        verify(args.stock.resolve(), args.corrected_native.resolve(), args.checked.resolve(), Path(work))
