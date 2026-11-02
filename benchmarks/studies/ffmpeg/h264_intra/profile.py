"""Attribute one warmed full H.264 decode to the actually selected predictor callbacks."""
import subprocess

from benchmarks.studies.core.compiler_exports.replay import observe_ir
from benchmarks.studies.ffmpeg.h264_intra.dispatch import compare


def profiles(products, streams, directory, original_samples, exports):
    probes = [products[arm] / "dispatch" for arm in ("stock", "after", "portable")]
    dispatch = compare(*probes, prefix=["valgrind", "--quiet", "--tool=none"])
    rows = {}
    for name, stream in streams.items():
        rows[name] = {}
        for arm, product in products.items():
            field = "checked" if arm == "after" else arm
            selected = [slot for slot in dispatch if slot["selected"]]
            targets = {"registered_callbacks": {slot[field] for slot in selected}}
            for slot in selected:
                targets.setdefault(slot["table"], set()).add(slot[field])
            targets.update({name: {"vive_" + name} for name in exports})
            prefix = directory / (name + "-" + arm + ".cg")
            with prefix.with_suffix(".stderr").open("wb") as log:
                result = subprocess.check_output(
                    ["valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no",
                     "--toggle-collect=decode_clip", "--dump-after=decode_clip",
                     "--callgrind-out-file=" + str(prefix), product / "resident", "decode", stream, "1"],
                    stderr=log, text=True)
            _, frames, sample = map(int, result.split())
            if (frames, sample) != original_samples[name]:
                raise ValueError(f"Guest frame or sample changed for {name} with {arm}")
            # The original client calls decode_clip once to warm and once inside its timer.
            counters = observe_ir(prefix.with_suffix(".cg.2"), predicates={
                key: (lambda caller, callee, symbols=symbols: callee in symbols)
                for key, symbols in targets.items()})
            rows[name][arm] = {"frames": frames, "sample": sample, **counters}
    return {"region": "One complete warmed decode_clip, including flush, frame receive and release.",
            "dispatch": dispatch, "rows": rows}
