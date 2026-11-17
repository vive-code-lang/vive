"""Qualify Matroska block-side-data dispatch and AV1 enhancement against real packets."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from matroska.additional.build import ROOTS
from h26x.lcevc_decode_frames.check import compare_planes, decode
from h26x.tests.lcevc_sdk import seeded_cli
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object

SOURCE = Path("libavformat/matroskadec.c")


def client(build, work, name, source):
    obj = registered_object(build, SOURCE, HERE / "probe.c", work / (name + ".o"), f'-DMKA_IMPLEMENTATION="{source}"')
    exe = work / name
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def packets(program, file):
    blob = subprocess.check_output([program, file])
    pos, out = 0, []
    while pos < len(blob):
        typ, size = struct.unpack_from("=cI", blob, pos)
        pos += 5
        out.append((typ, blob[pos:pos + size]))
        pos += size
    return out


def check(stock, checked, sample, hdr_sample, sdk):
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        native = work / "upstream" / SOURCE
        native.parent.mkdir(parents=True)
        shutil.copyfile(stock / "src" / SOURCE, native)
        subprocess.run(["git", "apply", HERE / "native-lcevc.patch"], cwd=work / "upstream", check=True,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)})
        for build, active in ((stock, False), (checked, True)):
            words = subprocess.check_output(["nm", "-u", build / SOURCE.with_suffix(".o")], text=True).split()
            imports = {w.lstrip("_") for w in words if w.lstrip("_").startswith("vive_mka_")}
            if imports != ({"vive_" + r for r in ROOTS} if active else set()):
                raise ValueError(f"unexpected Matroska roots: {imports}")
        original = client(stock, work, "original", stock / "src" / SOURCE)
        fixed = client(stock, work, "native", native)
        new = client(checked, work, "surface", checked / "src" / SOURCE)
        regular = [subprocess.check_output([p, "ordinary"]) for p in (original, fixed, new)]
        if not regular[0] or regular[0] != regular[1] or regular[1] != regular[2]:
            raise ValueError("ordinary mappings, HDR10+ or allocation errors differ")
        changed = [subprocess.check_output([p, "enhancement"]) for p in (original, fixed, new)]
        if changed[0] == changed[1] or changed[1] != changed[2]:
            raise ValueError("corrected LCEVC mapping or allocation errors differ")
        print(f"1,344 strict/WebM/mapping/refusal cases: {len(regular[0])} unchanged and {len(changed[2])} corrected observation bytes")
        baseline, expected, actual = (packets(p, sample) for p in (original, fixed, new))
        if expected != actual or not baseline or len(baseline) != len(actual):
            raise ValueError("AV1 source packet side data differs")
        prefix = bytes.fromhex("0000000000000004b4005000")
        for (old_kind, wrapped), (new_kind, coded) in zip(baseline, actual):
            if old_kind != b"O" or new_kind != b"L" or not wrapped.startswith(prefix) or wrapped[12:] != coded:
                raise ValueError("a mapped V-Nova packet lost or misidentified its enhancement bytes")
        print(f"{len(actual)} authentic AV1 packets expose all {sum(len(b) for _, b in actual)} LCEVC bytes")
        if hdr_sample:
            trace = [packets(p, hdr_sample) for p in (original, fixed, new)]
            if not any(t == b"H" for t, _ in trace[0]) or trace[0] != trace[1] or trace[1] != trace[2]:
                raise ValueError("the HDR10+ fixture did not retain its registered side data")
            print(f"{len(trace[0])} authentic HDR10+ packet records match")
        if sdk:
            corrected_object = registered_object(stock, SOURCE, native, work / "corrected-matroska.o")
            unmodified = seeded_cli(stock, work, "stock-cli")
            reference = seeded_cli(stock, work, "fixed-cli", extra_objects=[corrected_object])
            candidate = seeded_cli(checked, work, "checked-cli")
            before = decode(unmodified, sample, False, "libaom-av1")
            x, y = (decode(p, sample, False, "libaom-av1") for p in (reference, candidate))
            if not x[2] or x != y or x[1] == before[1]:
                raise ValueError(f"AV1 enhancement differs or did not occur: {before[1]}, {x[1]}, {y[1]}")
            if any(decode(p, sample, True, "libaom-av1") != before for p in (reference, candidate)):
                raise ValueError("exported AV1 base pictures changed")
            n = compare_planes((reference, candidate), work, sample, decoder="libaom-av1")
            print(f"AV1 sample: {n} matching raw plane bytes")
            print(f"{x[2]} AV1 frames: corrected-native and Surface enhanced frame CRCs match at {x[1]}, base {before[1]}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "sample"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--hdr-sample", type=Path)
    cli.add_argument("--sdk", action="store_true", help="decode the AV1 fixture with matched libaom and LCEVC SDK builds")
    a = cli.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.sample.resolve(), a.hdr_sample, a.sdk)
