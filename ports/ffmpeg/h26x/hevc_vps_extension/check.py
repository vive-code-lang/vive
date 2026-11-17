"""Compare VPS extension cursor, full stored state and diagnostics against pinned FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def ue(n):
    value = format(n + 1, "b")
    return "0" * (len(value) - 1) + value


def u(value, width):
    return format(value, f"0{width}b") if width else ""


def extension(*, mask=0x4000, split=0, layer=1, aux=1, view=0, direct=1,
              sets=2, extra=0, max_sub=(1, 1), profiles=1, profile_flags=(), index=0, rep=0,
              depth=(10, 10), chroma=1, crop=False, dpb_skip=False, dep=(2, 2),
              trailing=0, vui=0, prefix="", add_olss=0, mode=0, included=3):
    count = mask.bit_count()
    bits = prefix + "0" * (-len(prefix) % 8) + u(120, 8) + u(split, 1) + u(mask, 16)
    bits += u(2, 3) * max(0, count - split) + "1" + u(layer, 6)
    if not split:
        for i in range(count):
            bits += u(aux if i == bool(mask & 0x4000) else 0, 3)
    bits += u(view, 4)
    if view:
        bits += u(1, view)
        if mask & 0x4000:
            bits += u(0, view)
    bits += u(direct, 1)
    if not direct:
        bits += ue(extra) + ("1" if extra else "")
    bits += "1" + u(max_sub[0] - 1, 3) + u(max_sub[1] - 1, 3)
    bits += "1" + u(3, 3) + "1" + ue(profiles - 1)
    for i in range(max(0, profiles - 2)):
        signalled = i < len(profile_flags) and profile_flags[i]
        bits += u(signalled, 1)
        if signalled:
            bits += u(1, 8) + u(1 << 30, 32) + "0" * 48
        bits += u(120, 8)
    bits += ue(add_olss) + u(mode, 2)
    if sets == 1:
        bits += "0"
    outputs = 2 if included else 1
    bits += u(index, (profiles - 1).bit_length()) * outputs
    bits += ue(rep) + u(640, 16) + u(480, 16) + "1" + u(chroma, 2)
    bits += "1" if chroma == 3 else ""
    bits += u(depth[0] - 8, 4) + u(depth[1] - 8, 4) + u(crop, 1)
    if crop:
        bits += "".join(map(ue, (1, 7, 3, 2)))
    bits += "10" + ("" if direct else "1") + u(dpb_skip, 1)
    for j in range(max(max_sub)):
        if j and dpb_skip:
            bits += "0"
        else:
            bits += "".join(ue(k + j) for k in range(outputs)) + ue(j + 1) + ue(j)
    bits += ue(dep[0] - 2) + "1" + u(dep[1], dep[0])
    bits += ue(trailing) + "0" * (8 * min(trailing, 64)) + u(vui, 1)
    return bits


def record(bits, *, layers=2, sets=2, base=0, start=0, included=3):
    tail = bits + "0" * (-len(bits) % 8)
    payload = int(tail or "0", 2).to_bytes(len(tail) // 8, "big")
    return struct.pack(">6BHQ", layers, sets, 1, 0, base, start, len(bits), included) + payload


def corpus():
    rng = random.Random(0x565053)
    standard = extension()
    yield record(standard, layers=1)
    yield record(standard, layers=3)
    yield record(standard, sets=3)
    for start in range(8):
        yield record(extension(prefix="1" * start), start=start)
    for settings in (dict(mask=0), dict(mask=1), dict(mask=0x1000, aux=2),
                     dict(mask=0x5000, aux=1, view=4), dict(mask=0x5000, aux=3),
                     dict(mask=0x5000, split=1), dict(layer=63), dict(layer=6),
                     dict(direct=0, extra=2), dict(direct=0, extra=0), dict(direct=0, sets=1, extra=1),
                     dict(profiles=3, index=3), dict(profiles=3, index=2), dict(add_olss=1),
                     dict(mode=1), dict(rep=1), dict(depth=(8, 12)), dict(depth=(17, 17)),
                     dict(crop=True, chroma=3, max_sub=(4, 2), dpb_skip=True),
                     dict(dep=(33, 0)), dict(dep=(4, 3)), dict(dep=(32, 0x80000001)),
                     dict(trailing=4097), dict(trailing=3, vui=1), dict(included=0)):
        yield record(extension(**settings), sets=settings.get("sets", 2), included=settings.get("included", 3))
    # These PTLs force a native reader to re-enter Surface at a non-byte
    # boundary after a complete profile, and to refuse inside that profile.
    nested = extension(profiles=4, profile_flags=(True, False), index=3)
    yield record(nested)
    for end in range(44, 180, 3):
        sample = bytearray(record(nested[:end]))
        if end % 8:
            sample[-1] |= (1 << (8 - end % 8)) - 1
        yield bytes(sample)
    for end in range(len(standard) + 1):
        yield record(standard[:end])
    for i in range(len(standard)):
        yield record(standard[:i] + str(1 - int(standard[i])) + standard[i + 1:])
    for _ in range(300):
        size = rng.randrange(1, 400)
        yield record(u(rng.getrandbits(size), size))

    # Exercise the outer decoder's distinction between rejecting a broken VPS
    # and installing its base layer when only the extension is unsupported.
    prefix = ("000011" + u(1, 6) + "0001" + "1" * 16
              + u(1, 8) + u(1 << 30, 32) + "0" * 48 + u(120, 8)
              + "1" + ue(2) + ue(1) + ue(0) + u(1, 6) + ue(1) + "11" + "01")
    for settings in ({}, dict(profiles=3, index=2, crop=True, chroma=3),
                     dict(mask=0), dict(mask=1), dict(mask=0x1000, aux=2),
                     dict(layer=63), dict(layer=8), dict(rep=3), dict(dep=(4, 7)),
                     dict(dep=(32, 0x80000001)), dict(vui=1)):
        yield record(extension(prefix=prefix, **settings), layers=0)
    complete = extension(prefix=prefix)
    for end in range(len(prefix), len(complete) + 1):
        yield record(complete[:end], layers=0)


def run(build, data):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "hevc-vps-ext-probe"],
                   cwd=build, check=True)
    return subprocess.run([build / "hevc-vps-ext-probe"], input=data, capture_output=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    args = parser.parse_args()
    records = list(corpus())
    wire = b"".join(records)
    a, b = (run(path.resolve(), wire) for path in (args.stock, args.checked))
    size, extra = divmod(len(a.stdout), len(records))
    assert size and not extra and len(a.stdout) == len(b.stdout)
    for i, sample in enumerate(records):
        pos = i * size
        if a.stdout[pos:pos + size] != b.stdout[pos:pos + size]:
            raise AssertionError(f"state or cursor mismatch in case {i}, input {sample.hex()}")
    assert a.stderr == b.stderr, "diagnostics differ"
    accepted = sum(struct.unpack_from("=i", a.stdout, i * size)[0] == 0 for i in range(len(records)))
    print(f"{len(records)} stock-equivalent calls, {accepted} accepted, {len(records)-accepted} refused")


if __name__ == "__main__":
    main()
