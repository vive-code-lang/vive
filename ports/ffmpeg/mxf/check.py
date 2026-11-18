"""Compare packets, seeks and metadata through two registered MXF readers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


PARTITION = bytes.fromhex("060e2b34020501010d01020101")
PRIMER = bytes.fromhex("060e2b34020501010d01020101050100")


def mutate(src):
    """Change one MXF field at a time, preserving the remainder of the source."""
    first = src.index(PARTITION + b"\x02")
    n = src[first + 16]
    payload = first + 17 + (n & 127 if n & 128 else 0)

    def replace(pos, value):
        return src[:pos] + value + src[pos + len(value):]

    yield "run-in", b"run-in\x06\x0e\x2b\x01" + src
    yield "truncated-key", src[:first + 13]
    yield "truncated-ber", src[:first + 17]
    yield "too-wide-ber", replace(first + 16, b"\x89")
    yield "oversize-ber", replace(first + 16, b"\x88" + b"\xff" * 8)
    yield "short-partition", src[:payload + 32]
    yield "partition-offset", replace(payload + 8, bytes.fromhex("0000000000000001"))
    yield "bad-previous", replace(payload + 16, b"\xff" * 8)
    yield "footer-past-eof", replace(payload + 24, (len(src) + 333).to_bytes(8, "big"))
    yield "negative-body", replace(payload + 52, b"\x80" + bytes(7))
    yield "unknown-op", replace(payload + 76, bytes.fromhex("7e7e"))
    yield "empty-containers", replace(payload + 80, bytes(4))
    primer = src.find(PRIMER)
    if primer >= 0:
        b = src[primer + 16]
        at = primer + 17 + (b & 127 if b & 128 else 0)
        yield "primer-too-many", replace(at, (65537).to_bytes(4, "big"))
        yield "primer-unsupported", replace(at + 4, (17).to_bytes(4, "big"))
        yield "primer-truncated", src[:at + 14]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stock", type=Path, help="stock ffprobe executable")
    ap.add_argument("candidate", type=Path, help="candidate ffprobe executable")
    ap.add_argument("inputs", type=Path, nargs="+", help="MXF files or directories containing .mxf")
    args = ap.parse_args()
    media = [f for path in args.inputs for f in (sorted(path.glob("*.mxf")) if path.is_dir() else [path])]
    if not media:
        ap.error("provide at least one MXF fixture")
    probe = ["-v", "error", "-show_data_hash", "sha256", "-show_packets", "-show_streams", "-show_format", "-of", "json"]

    def compare(case):
        file, intervals = case
        options = [*probe, *(["-read_intervals", intervals] if intervals else []), str(file)]
        stock, candidate = [subprocess.run([tool, *options], capture_output=True) for tool in (args.stock, args.candidate)]
        if (stock.returncode, stock.stdout) != (candidate.returncode, candidate.stdout):
            raise RuntimeError(f"{file.name} intervals={intervals!r}: packet, metadata or exit status differed")

    with TemporaryDirectory() as work:
        bad = []
        for name, contents in mutate(media[0].read_bytes()):
            path = Path(work, name + ".mxf")
            path.write_bytes(contents)
            bad.append((path, None))
        cases = [(f, interval) for f in media for interval in (None, "0.21%+#7,0.03%+#5")]
        with ThreadPoolExecutor() as pool:
            list(pool.map(compare, cases + bad))
    print(f"Matched {len(media)} complete MXFs, {len(media)} seek sequences and {len(bad)} damaged/run-in variants.")


if __name__ == "__main__":
    main()
