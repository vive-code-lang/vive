"""Check slice-header wire syntax, partial cursors, raster geometry, real edits and VVC FATE."""
import argparse
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.vvc_parser.check import fate_targets
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object

RICH, RECT, ENTROPY, INTER, NO_PH, NO_PPS, NO_SPS, PUBLIC, SUBPIC, ENTRIES, SINGLE, OVERSIZE, INHERIT_ALF, INVALID_TILE_WRITE, CONTRADICT_INFERENCE = (
    1 << i for i in range(15)
)


def ub(n, v):
    return format(v, f"0{n}b") if n else ""


def ue(value):
    binary = format(value + 1, "b")
    return "0" * (len(binary) - 1) + binary


def se(value):
    return ue(-2 * value if value <= 0 else 2 * value - 1)


def payload(flags=0, tiles=4, address=0, run=1, slice_type=2, subpic=5, nal=0):
    """Write just the chosen fixture grammar, independently of the CBS writer."""
    bits = ub(8, 0) + ub(5, nal) + "001" + "0"
    if flags & SUBPIC:
        bits += ub(3, subpic)
    addresses = (1 if flags & SINGLE else 2) if flags & RECT else tiles
    bits += ub((addresses - 1).bit_length(), address)
    if flags & RICH:
        bits += "10"
    if not flags & RECT and tiles - address > 1:
        bits += ue(run - 1)
    if flags & INTER:
        bits += ue(slice_type)
    if 7 <= nal <= 10:
        bits += "1"
    if flags & RICH:
        if not flags & INHERIT_ALF:
            bits += "1" + ub(3, 2) + ub(3, 1) + ub(3, 6) + "10" + ub(3, 4) + "1" + ub(3, 2) + "0"
        bits += "10"  # LMCS and explicit scaling-list use.
    if slice_type != 2:
        bits += "1" + ue(0) + "1"  # Override list 0, then choose CABAC initialization.
    if flags & RICH:
        bits += se(-2) + se(1) + se(-1) + se(2)
        bits += "1" + "10"  # Chroma-offset-list use, luma/chroma SAO.
        bits += "10" + se(-3) + se(2)  # Deblocking overrides and offsets.
        bits += "000" + ub(3, 5) + "1"  # Dependent quantization, sign hiding, transform skip, rice, reverse.
        bits += ue(3) + ub(8, 0xa9) + ub(8, 0x00) + ub(8, 0x6f)
    if flags & ENTRIES and not flags & OVERSIZE:
        if flags & RECT:
            if flags & SINGLE:
                total = 2 if flags & ENTROPY else 1
            else:
                total = 2 * (4 if flags & ENTROPY else 3)
        elif flags & ENTROPY:
            total = sum(2 + i // 2 for i in range(address, address + run))
        else:
            total = run
        if total > 1:
            bits += ue(1) + "".join(ub(2, i % 4) for i in range(total - 1))
    bits += "1"
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def record(flags, tiles, data, cut=None, capacity=None):
    return struct.pack(">IHHII", flags, tiles, len(data) + 4 if capacity is None else capacity,
                       8 * len(data) if cut is None else cut, len(data)) + data


def compile_probe(build, work, label):
    src = Path("libavcodec/cbs_h266.c")
    obj = registered_object(build, src, HERE / "probe.c", work / (label + ".o"))
    exe = work / label
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def run(prog, mode, tape):
    return subprocess.check_output([prog, mode], input=tape)


def observations(output):
    return re.split(rb"^CASE [0-9]+\n", output, flags=re.M)[1:]


def parsed(case):
    row = re.search(rb"^R (-?\d+) (\d+) address=(\d+) tiles=(\d+) entries=(\d+)", case, re.M)
    return tuple(map(int, row.groups()))


def same(left, right, tag):
    if left != right:
        at = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
        raise ValueError(f"{tag} differs at {at}: {left[max(0, at-60):at+120]!r} vs {right[max(0, at-60):at+120]!r}")


def geometry(programs):
    wide = payload(tiles=300, address=0, run=300)
    past = payload(tiles=4, address=2, run=3)
    tape = (record(PUBLIC, 300, wide) + record(PUBLIC, 4, past) +
            record(PUBLIC | INVALID_TILE_WRITE, 4, payload(tiles=4, address=2, run=2)))
    old, native, checked = (observations(run(p, "tape", tape)) for p in programs)
    for a, b in zip(native, checked):
        same(a, b, "repaired raster")
    if parsed(old[0])[:4] != (0, 8*len(wide), 0, 43) or parsed(native[0])[:4] != (0, 8*len(wide), 0, 299):
        raise ValueError(f"unexpected 300-tile control: {parsed(old[0])}, {parsed(native[0])}")
    if b"BYTES" + wide.hex().encode() + b" guard=a5" not in native[0] or b"PUBLIC 0 1 299 " not in native[0]:
        raise ValueError("300 tiles did not survive the registered reader and writer")
    status, cursor, address, incoming, _ = parsed(native[1])
    if parsed(old[1])[0] != 0 or status >= 0 or cursor != 22 or address != 2 or incoming != 19:
        raise ValueError(f"unexpected range refusal: {parsed(old[1])}, {parsed(native[1])}")
    if not re.search(rb"^PUBLIC -\d+", native[1], re.M):
        raise ValueError("the public CBS reader admitted an overlong raster run")
    if not (re.search(rb"^W 0 ", old[2], re.M) and re.search(rb"^W -\d+ 19 ", native[2], re.M) and
            re.search(rb"^PUBLICWRITE -\d+ 0 ", native[2], re.M)):
        raise ValueError("the direct and public writer did not refuse the overlong typed run")
    print("300 tiles round-trip through CBS. Pinned FFmpeg stores 43 instead of 299. "
          "A three-tile run from address 2 in a four-tile picture refuses on read at bit 22 and on write at bit 19.")


def syntax(programs):
    recipes = (
        (0, 1, 0, 1, 2, 0), (RICH, 4, 1, 2, 2, 0),
        (RICH | INTER, 4, 2, 2, 0, 0), (RICH | INTER | INHERIT_ALF, 4, 1, 2, 1, 0),
        (SUBPIC | ENTRIES | ENTROPY, 4, 1, 3, 2, 0), (SUBPIC | RECT | ENTRIES, 4, 1, 1, 2, 0),
        (SUBPIC | RECT | ENTRIES | ENTROPY, 4, 1, 1, 2, 0),
        (SUBPIC | RECT | ENTRIES | SINGLE | ENTROPY, 4, 0, 1, 2, 0),
        (RICH | SUBPIC | RECT | SINGLE | ENTRIES, 4, 0, 1, 2, 8),
    )
    records, valid = [], []
    for flags, n, at, run_length, kind, nal in recipes:
        wire = payload(flags, n, at, run_length, kind, nal=nal)
        valid.append((len(records), wire))
        records.append(record(flags, n, wire))
        for nbits in range(len(wire) * 8):
            records.append(record(flags, n, wire, cut=nbits))
        for capacity in range(len(wire)):
            records.append(record(flags, n, wire, capacity=capacity))
    negatives = [record(mask, 4, payload()) for mask in (NO_PH, NO_PPS, NO_SPS)]
    negatives += [record(SUBPIC, 4, payload(SUBPIC, subpic=7)),
                  record(ENTRIES | ENTROPY | OVERSIZE, 4, payload(ENTRIES | ENTROPY | OVERSIZE, run=2))]
    records.append(record(CONTRADICT_INFERENCE, 4, payload()))
    records.extend(negatives)
    tape = b"".join(records)
    outputs = [run(p, "tape", tape) for p in programs]
    same(outputs[0], outputs[1], "unchanged syntax")
    same(outputs[1], outputs[2], "Surface syntax")
    rows = observations(outputs[2])
    for index, wire in valid:
        if parsed(rows[index])[0] != 0 or b"BYTES" + wire.hex().encode() + b" guard=a5" not in rows[index]:
            raise ValueError(f"independent full header {index} failed: {rows[index][-900:]!r}")
    if any(parsed(row)[0] >= 0 for row in rows[-len(negatives):]):
        raise ValueError("missing context, invalid subpicture, or entry overflow was accepted")
    conflict = rows[-len(negatives) - 1]
    if parsed(conflict)[0] or not re.search(rb"^W -\d+ ", conflict, re.M):
        raise ValueError("the writer accepted a typed field that contradicts its inference")
    print(f"{len(records)} direct read/write histories, {len(outputs[2])} identical cursor, partial-field, trace and staged write bytes")


def nals(path):
    return nals_from_bytes(path.read_bytes())


def tape(items):
    return b"".join(struct.pack(">I", len(item)) + item for item in items)


def clips(programs, samples):
    files = sorted((samples / "vvc").glob("*.vvc")) + sorted((samples / "vvc-conformance").glob("*.bit"))
    chosen = {}
    for path in sorted(files, key=lambda p: p.stat().st_size):
        units = nals(path)
        for i, u in enumerate(units):
            if len(u) >= 6 and (u[4] >> 3 <= 3 or 7 <= u[4] >> 3 <= 10):
                chosen.setdefault(u[5] >> 7, (path, units[:i + 4]))
        if len(chosen) == 2:
            break
    if set(chosen) != {0, 1}:
        raise ValueError("no independently authored fixtures for both picture-header forms")
    for form, (source, units) in chosen.items():
        normal = [run(p, "public", tape(units)) for p in programs]
        same(normal[0], normal[1], source.name); same(normal[1], normal[2], source.name)
        if not re.search(rb"^SYNTAX 0 .*?ph=" + str(form).encode() + rb"/", normal[2], re.M):
            raise ValueError(f"public slice header was not reached in {source}")
        slice_pos = next(i for i, u in enumerate(units) if len(u) >= 6 and
                         (u[4] >> 3 <= 3 or 7 <= u[4] >> 3 <= 10) and (u[5] >> 7) == form)
        prefix, slice_unit = units[:slice_pos], units[slice_pos]
        for damaged in (slice_unit[:5], slice_unit[:6], slice_unit[:8], slice_unit[:12]):
            results = [run(p, "public", tape([*prefix, damaged])) for p in programs]
            same(results[0], results[1], "damaged " + source.name); same(results[1], results[2], "damaged " + source.name)
        print(f"{source.name}: public {'embedded' if form else 'external'} PH, partial bit cursors, rewritten bytes and four damaged histories match")


def fate(build, samples, work):
    src = (build / "src").resolve()
    targets = list(fate_targets(src, samples))
    reports = work / "tests/data/fate"
    reports.mkdir(parents=True)
    for name, options in targets:
        cmd = shlex.join(["framecrc", *map(str, options)])
        subprocess.run([src / "tests/fate-run.sh", "fate-" + name, samples, "", build, cmd], cwd=work, check=True)
        if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
            raise ValueError(f"incomplete FATE result for {name}")
    return len(targets)


def check(stock, native, checked, samples):
    for build, active in ((stock, False), (native, False), (checked, True)):
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"], text=True)
        if ("vive_vvsh_slice" in symbols) != active:
            raise ValueError(f"{build} has the wrong slice-header registration")
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        programs = [compile_probe(b, work, n) for b, n in ((stock, "stock"), (native, "native"), (checked, "checked"))]
        geometry(programs)
        syntax(programs)
        clips(programs, samples)
        src = samples / "vvc/Hierarchical.bit"
        def rewrite(build, flags):
            return subprocess.check_output([build / "ffmpeg", "-v", "error", "-i", src, "-map", "0:v:0",
                                            "-c", "copy", *flags, "-f", "vvc", "pipe:1"])
        outputs = [rewrite(b, ["-bsf:v", "vvc_metadata=aud=insert"]) for b in (stock, native, checked)]
        same(outputs[0], outputs[1], "metadata"); same(outputs[1], outputs[2], "metadata")
        changed = outputs[2] != rewrite(stock, [])
        if not changed or not any(len(u) > 5 and u[4] >> 3 == 20 for u in nals_from_bytes(outputs[2])):
            raise ValueError("VVC metadata filter did not insert an AUD")
        print(f"{len(outputs[2])} identical edited bytes from the registered VVC metadata filter")
        for mode, b in (("native", native), ("checked", checked)):
            print(f"{mode}: {fate(b, samples, work / ('fate-' + mode))} upstream decoder references pass")


def nals_from_bytes(data):
    return [b"\0\0\1" + u for u in re.split(rb"\x00\x00(?:\x00)?\x01", data) if u]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("stock", "native", "checked", "samples"):
        parser.add_argument(option, type=Path)
    a = parser.parse_args()
    check(*(getattr(a, k).resolve() for k in ("stock", "native", "checked", "samples")))
