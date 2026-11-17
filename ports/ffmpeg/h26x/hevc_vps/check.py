"""Compare HEVC PTL, HRD and VPS state transitions with FFmpeg 8.1.1."""
import argparse
from collections import Counter
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
FATE = ("HRD_A_Fujitsu_2", "HRD_A_Fujitsu_3", "VPSID_A_VIDYO_1", "VPSID_A_VIDYO_2",
        "Main_422_10_A_RExt_Sony_1", "Main_422_10_B_RExt_Sony_1")


def u(n, width):
    return f"{n:0{width}b}"


def ue(n):
    code = f"{n + 1:b}"
    return "0" * (len(code) - 1) + code


def profile(pid, compatible, rng):
    return (u(rng.randrange(4), 2) + u(rng.randrange(2), 1) + u(pid, 5)
            + "".join("1" if i in compatible else "0" for i in range(32))
            + u(rng.getrandbits(48), 48))


def ptl(present, layers, pid, compatible, salt):
    rng = random.Random(salt)
    bits = profile(pid, compatible, rng) if present else ""
    bits += u(rng.randrange(256), 8)
    flags = [(bool((i + salt) & 1), bool((i + salt) & 2)) for i in range(layers - 1)]
    if flags:
        bits += "".join(f"{int(p)}{int(l)}" for p, l in flags) + "00" * (8 - len(flags))
    for i, (has_profile, has_level) in enumerate(flags):
        if has_profile:
            bits += profile((pid + 3 * i) % 32, {(i + 4) % 11}, rng)
        if has_level:
            bits += u(rng.randrange(256), 8)
    return bits


def hrd(common, layers, seed, rates, cpb_count=2, bad_layer=None):
    nal, vcl, sub = rates if common else tuple(bool(seed & (1 << i)) for i in range(3))
    bits = f"{int(nal)}{int(vcl)}" if common else ""
    if common and (nal or vcl):
        bits += str(int(sub))
        if sub:
            bits += u(244, 8) + u(19, 5) + "1" + u(13, 5)
        bits += u(5, 4) + u(9, 4) + (u(11, 4) if sub else "") + u(27, 5) + u(2, 5) + u(15, 5)
    for i in range(layers):
        rate = (seed + i) % 4
        fixed, within, low = rate == 0, rate == 1, rate == 2
        bits += str(int(fixed))
        if not fixed:
            bits += str(int(within))
        if fixed or within:
            bits += ue(65535 + i)
        else:
            bits += str(int(low))
        if low:
            count = (i + seed) % 4 + 1
        else:
            if i == bad_layer:
                return bits + ue(32)
            count = cpb_count
            bits += ue(count - 1)
        for cpb_set in range(int(nal) + int(vcl)):
            for j in range(count):
                bits += ue(j * 9 + i) + ue((j + 17) * (cpb_set + 1))
                if sub:
                    bits += ue(2 + j) + ue(0x10001 + i)
                bits += str((i + j + cpb_set) & 1)
    return bits


def vps(*, vid=0, olayers=1, layers=1, pid=1, dpb=3, reorder=1,
        sets=1, timing=False, hrd_count=0, common_second=True, invalid_cpb=False,
        extension=False):
    bits = (u(vid, 4) + "11" + u(olayers - 1, 6) + u(layers - 1, 3) + "1" + "1" * 16
            + ptl(True, layers, pid, {1}, pid + layers) + "1")
    bits += (ue(dpb - 1) + ue(reorder) + ue(0)) * layers
    bits += u(olayers - 1, 6) + ue(sets - 1) + "1" * ((sets - 1) * olayers)
    bits += str(int(timing))
    if timing:
        bits += u(1001, 32) + u(60000, 32) + "1" + ue(1) + ue(hrd_count)
        for i in range(hrd_count):
            common = not i or common_second
            bits += ue(i) + (str(int(common)) if i else "")
            bits += hrd(common, layers, 0, (True, True, True), bad_layer=0 if invalid_cpb else None)
    if olayers > 1:
        bits += str(int(extension))
    return bits


def cases():
    for pid in range(32):
        for comp in (set(), {2}, {4}, {5, 9}, {0, 2, 6, 10}):
            layers = 1 + pid % 7
            for present in (0, 1):
                bits = ptl(present, layers, pid, comp, pid + 3)
                yield f"PTL {pid}/{sorted(comp)}/{present}", (1, present, layers, 8, pid % 8), bits
    layers = 7
    bits = ptl(1, layers, 0, {2, 9}, 17)
    for point in range(len(bits) + 1):
        yield f"PTL truncation at {point}", (1, 1, layers, 8, 2), bits[:point]

    for seed in range(16):
        for common in (0, 1):
            for rates in ((False, False, False), (True, False, True),
                          (False, True, False), (True, True, True)) if common else ((0, 0, 0),):
                layers = 1 + seed % 7
                for count in (1, 5, 32):
                    bits = hrd(common, layers, seed, rates, count)
                    yield f"HRD {seed}/{common}/{rates}/{count}", (2, common, layers, seed, seed % 8), bits
                for i in range(layers):
                    if (seed + i) % 4 != 2:
                        bits = hrd(common, layers, seed, rates, bad_layer=i)
                        yield f"HRD invalid CPB at {i}", (2, common, layers, seed, 0), bits
    bits = hrd(1, 5, 9, (False, True, True))
    for point in range(0, len(bits), 11):
        yield f"HRD truncation at {point}", (2, 1, 5, 9, 4), bits[:point]

    for pid in (0, 1, 2, 5, 12):
        for layers in (1, 3, 7):
            for timing, count in ((False, 0), (True, 0), (True, 1), (True, 2)):
                bits = vps(pid=pid, layers=layers, timing=timing, sets=2, hrd_count=count)
                yield f"VPS {pid}/{layers}/{count}/{timing}", (3, 0, 0, 0, 0), bits
    base = vps(vid=2)
    for label, seed, bits in (("first", 0, base), ("identical", 3, base),
                              ("other slot", 1, vps(vid=7)), ("bad replacement", 3, base[:100]),
                              ("replace", 3, vps(vid=2, pid=5)), ("base flag", 1, "0010" + "00" + base[6:]),
                              ("unavailable base", 1, base[:5] + "0" + base[6:]),
                              ("reserved", 1, base[:16] + "0" * 16 + base[32:]),
                              ("eight temporal layers", 1, base[:12] + "111" + base[15:]),
                              ("invalid DPB", 1, vps(vid=2, dpb=18)),
                              ("strict reorder", 5, vps(vid=2, dpb=1, reorder=3)),
                              ("permissive reorder", 1, vps(vid=2, dpb=1, reorder=3)),
                              ("too many sets", 1, vps(vid=2, sets=1025)),
                              ("too many HRD", 1, vps(vid=2, timing=True, sets=1, hrd_count=2)),
                              ("second HRD without common", 1, vps(vid=2, timing=True, sets=2, hrd_count=2, common_second=False)),
                              ("invalid CPB in VPS", 1, vps(vid=2, timing=True, hrd_count=1, invalid_cpb=True)),
                              ("layer sets", 1, vps(vid=2, olayers=3, sets=3))):
        yield "VPS " + label, (3, 0, 0, seed, 0), bits
    for label, limit, bits in (("object allocation", 1, vps(vid=2, pid=2)),
                               ("raw copy allocation", 2048, base + "0" * 32768),
                               ("HRD allocation", 2048, vps(vid=2, timing=True, hrd_count=1))):
        yield "VPS " + label, (3, limit, 0, 3, 0), bits
    for point in range(4, len(base), 3):
        yield f"VPS truncation at {point}", (3, 0, 0, 0, 0), base[:point]


def observe(build, wire, unchecked=False):
    target = "hevc-parameters-unchecked-client" if unchecked else "hevc-parameters-client"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", target], cwd=build, check=True)
    run = subprocess.run([build / target], input=wire, capture_output=True, check=True)
    records, start = [], 0
    while start < len(run.stdout):
        status, cursor, size = struct.unpack_from("=iii", run.stdout, start)
        stop = start + 12 + size
        assert size >= 0 and stop <= len(run.stdout)
        records.append((status, cursor, run.stdout[start + 12:stop]))
        start = stop
    return records, run.stderr.splitlines()


def stream_sets(streams):
    for stream in streams:
        seen = set()
        for unit in re.split(b"\x00\x00+\x01", stream.read_bytes())[1:]:
            if len(unit) < 3 or (unit[0] >> 1) & 63 != 32:
                continue
            rbsp = unit.replace(b"\x00\x00\x03", b"\x00\x00")
            if rbsp not in seen:
                seen.add(rbsp)
                yield stream, rbsp


def compare(stock, checked, streams, unchecked=False):
    rows = list(cases())
    wire = bytearray()
    for _, header, bits in rows:
        bits = "0" * header[-1] + bits
        wire += struct.pack("=6I", *header, len(bits))
        size = (len(bits) + 7) // 8
        if size:
            wire += int(bits.ljust(size * 8, "0"), 2).to_bytes(size, "big")
    rbsp_count = 0
    for stream, rbsp in stream_sets(streams):
        rbsp_count += 1
        for label, options in (("fresh", 0), ("cache hit", 3)):
            header = (3, 0, 0, options, 16)
            rows.append((f"{stream.name} VPS {label}", header, ""))
            wire += struct.pack("=6I", *header, len(rbsp) * 8) + rbsp
    reference, expected_logs = observe(stock, wire, unchecked)
    actual, logs = observe(checked, wire, unchecked)
    assert len(reference) == len(actual) == len(rows)
    for (name, header, _), a, b in zip(rows, reference, actual):
        if a != b:
            difference = next((i for i, (x, y) in enumerate(zip(a[2], b[2])) if x != y), None)
            raise AssertionError((name, header, "status/cursor", a[:2], b[:2], "field byte", difference))
    if expected_logs != logs:
        for i in range(max(len(expected_logs), len(logs))):
            if expected_logs[i:i + 1] != logs[i:i + 1]:
                raise AssertionError(("diagnostic", expected_logs[i:i + 1], logs[i:i + 1]))
    print("Direct parser with FFmpeg's " + ("unchecked reader" if unchecked else "configured reader"))
    for mode, label in ((1, "PTL"), (2, "HRD"), (3, "VPS")):
        outcomes = Counter(r[0] for row, r in zip(rows, reference) if row[1][0] == mode)
        print(f"{label}: {sum(outcomes.values())} inputs, {outcomes[0]} accepted, "
              f"{sum(outcomes.values()) - outcomes[0]} refused")
    print(f"{len(logs)} diagnostic levels and messages matched")
    if streams:
        print(f"{rbsp_count} VPS payloads exercised across {len(streams)} streams")


def qualify(stock, checked, streams, samples, unchecked=False):
    inputs = list(streams)
    if samples:
        inputs.extend(sorted(p for p in (samples / "hevc-conformance").iterdir()
                             if p.suffix in (".bit", ".bin")))
    inputs = list(dict.fromkeys(p.resolve() for p in inputs))
    compare(stock, checked, inputs)
    if unchecked:
        compare(stock, checked, inputs, unchecked=True)
    for stream in streams:
        args = ["-nostdin", "-v", "error", "-threads", "1", "-f", "hevc", "-i", stream,
                "-map", "0:v:0", "-f", "framemd5", "-"]
        a, b = (subprocess.check_output([build / "ffmpeg", *args]) for build in (stock, checked))
        frames = sum(line.startswith(b"0,") for line in a.splitlines())
        assert frames and a == b, stream
        print(f"{stream.name}: {frames} decoded frames matched")
    if samples:
        targets = ["fate-hevc-conformance-" + s for s in FATE]
        for build in (stock, checked):
            subprocess.run(["make", "-j", str(len(targets)), "SAMPLES=" + str(samples.resolve()), *targets],
                           cwd=build, check=True)
            for target in targets:
                name = target.removeprefix("fate-")
                report = (build / "tests/data/fate" / (name + ".rep")).read_text().split(":")
                assert report[:2] == [name, "0"], report[:2]
            print(f"{build.name}: {len(targets)} upstream HEVC FATE references passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("streams", type=Path, nargs="*")
    cli.add_argument("--fate-samples", type=Path)
    cli.add_argument("--unchecked", action="store_true", help="also compile the parser probes with an uncapped bit cursor")
    args = cli.parse_args()
    qualify(args.stock.resolve(), args.checked.resolve(), args.streams, args.fate_samples, args.unchecked)
