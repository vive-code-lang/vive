"""Change the Vive source and observe the original registered FFmpeg filter."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

import build
from bsf.mpeg4_unpack.check import HERE, SAN, cases, client, invoke, original_packets
from bsf.annexb_build import library
from bsf.annexb_controls import registration, relink

CHANGES = {
    "packed-marker": ("wire.vive", "eq value 112", "eq value 113"),
    "second-vop": ("wire.vive", "eq count 2", "eq count 3"),
    "nvop-limit": ("filter.vive", "le length 19", "le length 4"),
    "marker-edit": ("wire.vive", "bytes.store data position 0", "bytes.store data position 46"),
    "config-edit": ("filter.vive", "lt marker n -> edit done", "lt marker n -> done done"),
}


def replace(path, old, new):
    source = path.read_text()
    assert source.count(old) == 1, (path, old)
    path.write_text(source.replace(old, new))


def materialize(stage):
    source = stage / "ports/ffmpeg/bsf/mpeg4_unpack"
    source.mkdir(parents=True)
    (stage / "core").mkdir()
    (stage / "core/std").symlink_to(HERE.parents[3] / "core/std", target_is_directory=True)
    for name in ("wire.vive", "filter.vive", "unpack_vive.h", "mpeg4_unpack_adapter.h"):
        shutil.copyfile(HERE / name, source / name)
    return source


def mux(exe, movie, out):
    subprocess.run([exe, "-y", "-v", "error", "-fflags", "+bitexact", "-i", movie,
                    "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "mpeg4_unpack_bframes",
                    "-fflags", "+bitexact", "-map_metadata", "-1", "-f", "avi", out], check=True)
    return out.read_bytes()


def observation(exe, extra, ops):
    trace, _ = invoke(exe, extra, ops, False)
    rows = [line.split("\t") for line in trace.splitlines()]
    config = bytes.fromhex(next(row[1] for row in rows if row[0] == "C"))
    packets = [bytes.fromhex(row[-1]) for row in rows if row[0] == "P"]
    return config, packets


def difference(before, after):
    config, packets = before
    other_config, others = after
    changed = [index for index, (a, b) in enumerate(zip(packets, others)) if a != b]
    row = dict(config_offsets=[i for i, (a, b) in enumerate(zip(config, other_config)) if a != b],
               changed_packet_indices=changed, packet_counts=[len(packets), len(others)])
    if changed:
        i = changed[0]
        row["first_packet_sizes"] = [len(packets[i]), len(others[i])]
        row["first_byte_offset"] = next((j for j, (a, b) in enumerate(zip(packets[i], others[i])) if a != b),
                                        min(len(packets[i]), len(others[i])))
    return row


def grade(product, work, movie, core, cc, sanitize, local):
    work.mkdir(parents=True)
    native = core / ".lake/build/bin/nativeC"
    baseline = work / "baseline-client"
    client(product, baseline, sanitize)
    before_avi = mux(product / "ffmpeg", movie, work / "baseline.avi")
    extra, packets = original_packets(product, movie)
    inputs = {name: (config, ops) for name, config, ops, _ in cases(extra, packets)
              if name in ("original", "swap-19", "marker-0")}
    before = {name: observation(baseline, *args) for name, args in inputs.items()}
    results = {}
    for name, (module, old, new) in CHANGES.items():
        stage = work / name
        source = materialize(stage)
        replace(source / module, old, new)
        includes = stage / "link"
        lib = library(source, includes, core, native, cc, SAN if sanitize else [], local,
                      build.GROUPS, "unpack_vive.h", "VIVE_MPEG4_UNPACK_LOCAL")
        obj = stage / "registered.o" if local else None
        if obj:
            registration(product, includes, obj, unit="mpeg4_unpack_bframes")
        relink(product, None, lib, stage / "ffmpeg", obj, provider="mpeg4_unpack")
        exe = stage / "client"
        client(product, exe, sanitize, lib, obj)
        after = {case: observation(exe, *args) for case, args in inputs.items()}
        assert before["original"] != after["original"], name
        avi = mux(stage / "ffmpeg", movie, stage / "observed.avi")
        assert before_avi != avi, name
        target = "swap-19" if name in ("nvop-limit", "second-vop") else "marker-0"
        assert before[target] != after[target], name
        results[name] = {
            "source": [module, old, new],
            "original_avbsf": difference(before["original"], after["original"]),
            "selected_edge": {target: difference(before[target], after[target])},
            "original_avi_bytes": [len(before_avi), len(avi)],
            "avi_first_change": next(i for i, (a, b) in enumerate(zip(before_avi, avi)) if a != b),
        }
    source = materialize(work / "abandon")
    path = source / "filter.vive"
    replace(path, "drop_old: call discard item -> new_tail new_tail", "drop_old: jump new_tail")
    refusal = subprocess.run([native, "export", path, "unpack_packet", "vive_unpack_packet",
                              "--trust-foreign-module", path], capture_output=True, text=True)
    assert refusal.returncode == 1 and "different ownership states for 'item' at join" in refusal.stderr
    results["abandoned_saved_vop"] = {"exit": refusal.returncode, "diagnostic": refusal.stderr.strip()}
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "work", "original", "core", "report"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--cc", required=True)
    p.add_argument("--local-exports", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    result = grade(a.build.resolve(), a.work.resolve(), a.original.resolve(), a.core.resolve(),
                   a.cc, a.sanitize, a.local_exports)
    a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
