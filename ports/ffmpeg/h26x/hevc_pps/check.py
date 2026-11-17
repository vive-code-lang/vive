"""Compare HEVC picture parameter sets, packet consumption and reference pictures with FFmpeg."""
import argparse
import random
import shlex
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from h26x.hevc_pps.build import ROOTS, library
from upstream.native_probe import compile_unit, relink
from h26x.bit_fixtures import se, ue


def put(value, width):
    return format(value, f"0{width}b")


def pps(*, ident=0, sid=0, l0=0, l1=0, depth=None, cb=0, cr=0, transform=False,
        tiles=None, deblock=None, merge=0, ext=("", "", "", "")):
    s = ue(ident) + ue(sid) + "0000010" + ue(l0) + ue(l1) + se(2)
    s += "0" + str(int(transform)) + str(int(depth is not None))
    if depth is not None:
        s += ue(depth)
    s += se(cb) + se(cr) + "1010" + str(int(tiles is not None)) + "0"
    if tiles is not None:
        cols, rows, widths, heights = tiles
        s += ue(cols - 1) + ue(rows - 1) + str(int(widths is None))
        if widths is not None:
            s += "".join(ue(v - 1) for v in (*widths, *heights))
        s += "1"
    s += "1" + str(int(deblock is not None))
    if deblock is not None:
        s += "10" + se(deblock[0]) + se(deblock[1])
    s += "01" + ue(merge) + "1" + str(int(any(ext)))
    if any(ext):
        s += "".join(str(int(bool(x))) for x in ext) + "0000" + "".join(ext)
    return s


def layer(tree=False, count=1):
    s = "11" + put(7, 6) + ue(count) + put(5, 6) + "1"
    s += "".join(se(x) for x in (-3, 4, -5, 6)) + "1" + "".join(se(x) for x in (8, -9, 10, -11))
    s += "1" + ue(2) + ue(7) + ue(4) + ue(9)
    s += "1" + ue(0) + put(4, 6) + put(2 if tree else 1, 2) + "00" + ue(0) * 4 + "0000"
    if not tree:
        return s + se(-1) + se(2) + "00000"
    coeff = ue(0) + put(0, 9) + ue(2) + put(3, 9) + "1" + ue(1) + put(0, 9) + "0"
    leaf = "1" + coeff + "000"
    return s + "11" + leaf * 8 + ("0" + leaf) * 7


def cases():
    for label, bits in (
        ("initial", pps()), ("duplicate", pps()), ("replace", pps(deblock=(-6, 6))),
        ("PPS id", pps(ident=64)), ("SPS id", pps(sid=16)), ("missing SPS", pps(sid=1)),
        ("refs L0", pps(l0=15)), ("refs L1", pps(l1=31)), ("depth", pps(depth=4)),
        ("chroma Cb", pps(cb=-13)), ("chroma Cr", pps(cr=13)),
        ("tile columns", pps(tiles=(6, 2, None, None))), ("tile rows", pps(tiles=(2, 5, None, None))),
        ("uniform", pps(tiles=(3, 2, None, None))), ("one tile", pps(tiles=(1, 1, (), ()))),
        ("variable", pps(tiles=(3, 2, (1, 2), (1,)))), ("bad widths", pps(tiles=(2, 2, (5,), (1,)))),
        ("bad heights", pps(tiles=(2, 2, (1,), (4,)))), ("beta", pps(deblock=(-7, 0))),
        ("tc", pps(deblock=(0, 7))), ("merge", pps(merge=7)), ("secondary", pps(ident=1))):
        yield label, bits, 4, 10, 10, int(label == "secondary"), 0
    for count in (0, 1, 5, 6):
        coeffs = "".join(se(i - 2) + se(2 - i) for i in range(count + 1))
        rext = ue(2) + "11" + ue(1) + ue(count) + coeffs + ue(2) + ue(0)
        yield f"range {count}", pps(transform=True, ext=(rext, "", "", "")), 4, 12, 10, 0, 0
    for profile in (1, 4):
        yield "profile gate", pps(ext=("00" + ue(1) + ue(0), "", "", "")), profile, 10, 10, 0, 0
    for i, multi in enumerate((layer(), layer(True), layer(count=3))):
        yield f"multilayer {i}", pps(ext=("", multi, "", "")), 4, 10, 10, 0, 0
    dlt = "1" + put(2, 6) + put(0, 4) + "101" + "10" * 128
    dlt += "100" + put(3, 8) + put(6, 8) + put(1, 3) + put(4, 3) + put(2, 3) + "0"
    yield "depth table", pps(ext=("", "", dlt, "")), 4, 10, 10, 0, 0
    for n, mono, qp, bc in ((0, 1, 0, 10), (2, 1, 4, 10), (3, 0, -4, 12), (128, 0, 2, 10),
                             (129, 1, 10, 10), (1, 0, 12, 10), (1, 1, -12, 10), (1, 1, -11, 10),
                             (1, 0, 5, 11)):
        scc = "111" + se(qp + 5) + se(5) + se(3) + "1" + ue(n)
        scc += str(mono) + ue(2) + ("" if mono else ue(bc - 8))
        for c in range(1 if mono else 3):
            width = 10 if c == 0 else bc
            scc += "".join(put((i * 31 + c * 7) % (1 << width), width) for i in range(n))
        yield f"SCC {n}/{mono}/{qp}/{bc}", pps(ext=("", "", "", scc)), 9, 10, 12 if bc == 11 else bc, 0, 0
    together = pps(ext=("00" + ue(0) + ue(0), layer(), dlt, "000"))
    yield "all extensions", together, 9, 10, 10, 0, 0
    for stop in (0, 1, 2, 3, 8, 13, 25, 61, 79, len(together) // 2, len(together) - 2):
        yield f"truncated {stop}", together[:stop], 9, 10, 10, 0, 0
    yield "alloc refused", pps(depth=2), 4, 10, 10, 0, 1
    yield "copy refused", pps(depth=2) + "0" * 65536, 4, 10, 10, 0, 2


def compare(probes):
    corpus = list(cases())
    data = bytearray()
    for i, (_, raw, profile, y, c, slot, limit) in enumerate(corpus):
        offset = 0 if i < 3 else i % 8
        bits = "0" * offset + raw
        count = (len(bits) + 7) // 8
        data.extend(struct.pack("=7I", len(bits), offset, profile, y, c, slot, limit))
        if count:
            data.extend(int(bits.ljust(count * 8, "0"), 2).to_bytes(count, "big"))
    original, actual = (subprocess.run([exe], input=data, capture_output=True, check=True) for exe in probes)
    assert actual.stderr == original.stderr, (actual.stderr, original.stderr)
    at = 0
    for name, *_ in corpus:
        start = at
        ret, cursor, exists, same = struct.unpack_from("=4I", original.stdout, at)
        at += 16
        if exists:
            _, scalars = struct.unpack_from("=2I", original.stdout, at)
            at += 8 + scalars
            for _ in range(2):
                n, = struct.unpack_from("=I", original.stdout, at)
                at += 4 + n * 4
            at += 20 * 4
            n, = struct.unpack_from("=I", original.stdout, at)
            at += 4 + n
        assert original.stdout[start:at] == actual.stdout[start:at], (name, ret, cursor, exists, same)
        if name in ("variable", "range 5", "multilayer 1", "depth table", "SCC 128/0/2/10", "all extensions"):
            assert ret == 0 and exists and not same, name
        if name in ("duplicate", "refs L0", "refs L1"):
            assert ret == 0 and exists and same
        if name in ("alloc refused", "copy refused"):
            assert ret & (1 << 31) and same
    assert at == len(original.stdout) == len(actual.stdout)
    print(f"{len(corpus)} PPS calls matched including fields, cursor, diagnostics and object identity", flush=True)


def compare_mutations(probes):
    rng = random.Random(2390811)
    data = bytearray()
    count = 0
    for _, raw, profile, y, c, slot, limit in cases():
        if limit or len(raw) < 2:
            continue
        for _ in range(72):
            edited = list(raw)
            for _ in range(rng.randrange(1, 6)):
                at = rng.randrange(len(edited))
                edited[at] = str(int(edited[at]) ^ 1)
            if rng.randrange(3) == 0:
                edited = edited[:rng.randrange(len(edited))]
            offset = rng.randrange(8)
            bits = "".join(rng.choice("01") for _ in range(offset)) + "".join(edited)
            size = (len(bits) + 7) // 8
            data.extend(struct.pack("=7I", len(bits), offset, profile, y, c, slot, 0))
            data.extend(int(bits.ljust(size * 8, "0") or "0", 2).to_bytes(size, "big"))
            count += 1
    a, b = (subprocess.run([probe], input=data, capture_output=True, check=True) for probe in probes)
    assert (a.stdout, a.stderr) == (b.stdout, b.stderr), "mutated PPS state or diagnostics differ"
    print(f"{count} mutated and truncated PPS calls matched", flush=True)


def fate(stock, exe, samples, out, full):
    names = ("PPS_A_qualcomm_7", "TILES_A_Cisco_2", "TILES_B_Cisco_1", "WPP_A_ericsson_MAIN10_2",
             "WPP_HIGH_TP_444_8BIT_RExt_Apple_2", "SLIST_C_Sony_3", "TSKIP_A_MS_3")
    targets = ["fate-hevc-conformance-" + name for name in names]
    if full:
        listing = subprocess.check_output(["make", "fate-list", "SAMPLES=" + str(samples.resolve())], cwd=stock, text=True)
        targets = [target for target in listing.split() if target.startswith("fate-hevc-conformance-")]
    recipe = subprocess.check_output(["make", "-n", *targets, "SAMPLES=" + str(samples.resolve())], cwd=stock, text=True)
    commands = [shlex.split(line) for line in recipe.splitlines() if "fate-run.sh fate-" in line]
    assert {command[1] for command in commands} == set(targets)
    for label, binary in (("stock", stock), ("checked", exe.parent)):
        lane = out / ("fate-" + label)
        reports = lane / "tests/data/fate"
        reports.mkdir(parents=True, exist_ok=True)
        for command in commands:
            command[4] = str(binary)
            subprocess.run(command, cwd=lane, check=True)
            name = command[1].removeprefix("fate-")
            assert (reports / (name + ".rep")).read_text().split(":")[:2] == [name, "0"]
        print(f"{label}: {len(commands)} HEVC FATE references matched", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    p.add_argument("--fate-samples", type=Path)
    p.add_argument("--full", action="store_true", help="mutate fixture histories and run all configured HEVC conformance references")
    args = p.parse_args()
    stock, out = args.stock.resolve(), args.out.resolve()
    source = (stock / "src").resolve()
    overlay = out / "source"
    rel = Path("libavcodec/hevc/ps.c")
    changed = overlay / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / rel, changed)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"], cwd=overlay, check=True)
    link = out / "link"
    archive = library(link, args.native.resolve(), args.cc, PORT.parents[1] / "core/runtime")
    flags = ["-DCONFIG_LIBVIVE_HEVC_PPS=1", "-I", link]
    obj = out / "ps.o"
    compile_unit(stock, rel, changed, obj, flags)
    imports = subprocess.check_output(["nm", "-u", obj], text=True)
    assert all("vive_" + root in imports for root in ROOTS)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, (archive,))
    probes = []
    for name, path, opts, libs in (("stock", source / rel, [], ()), ("checked", changed, flags, (archive,))):
        probe = out / (name + "-probe")
        obj = probe.with_suffix(".o")
        compile_unit(stock, rel, HERE / "probe.c", obj, [*opts, f'-DVIVE_TEST_HEVC_PS="{path}"'])
        relink(stock, obj, probe, libs, probe=True)
        probes.append(probe)
    compare(probes)
    if args.full:
        compare_mutations(probes)
    if args.fate_samples:
        fate(stock, exe, args.fate_samples, out, args.full)


if __name__ == "__main__":
    main()
