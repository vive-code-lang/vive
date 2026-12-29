"""Exercise joined outcomes and cancellation on real and refused pthread launches."""
import json
import os
import subprocess

from check import CORE, HERE, NATIVE, replay


def reference():
    source = HERE / "destinations.vive"
    for entry, args, expected in [
        ("reserve", ["0"], 0), ("reserve", ["128"], 43),
        ("contest", [], 1), ("scatter", [], 1725),
    ]:
        result = subprocess.check_output([NATIVE, "reference", source, entry, *args])
        assert json.loads(result) == {"status": "ok", "result": expected}

    for left, right, value in [(0, 0, 39), (0, 1, 19), (1, 0, 290), (1, 1, 23)]:
        result = subprocess.check_output(
            [NATIVE, "reference", HERE / "results.vive", "outcomes", str(left), str(right)]
        )
        assert json.loads(result) == {"status": "ok", "result": value}


def workers(work):
    reference()
    groups = []
    for module, *entries in [
        ("flight", "run", "vive_flight"),
        ("results", "outcomes", "vive_outcomes", "sum_byte", "vive_sum_byte", "sum_point", "vive_sum_point",
         "snapshot_point", "vive_snapshot_point", "split_marks", "vive_split_marks",
         "paint_jobs", "vive_paint_jobs", "word_pair", "vive_word_pair", "weighted_pair", "vive_weighted_pair"),
        ("store", "run", "vive_store"),
        ("stop", "cancel_join", "vive_cancel"),
        ("tasks", "pair", "vive_pair", "grouped", "vive_grouped",
         "precancelled", "vive_precancelled"),
        ("fallback", "dispatch", "vive_fork"),
        ("lock", "after_error", "vive_after_error"),
        ("closures", "compute", "vive_compute", "settle", "vive_settle"),
        ("destinations", "reserve", "vive_reserve", "contest", "vive_contest", "scatter", "vive_scatter"),
    ]:
        source = HERE / (module + ".vive")
        grant = source if module == "fallback" else HERE.parents[1] / "sync.vive"
        if groups:
            groups.append("--from")
        groups.extend((source, *entries, "--trust-foreign-module", grant))
    with (work / "workers.h").open("w") as header:
        subprocess.run([NATIVE, "export-local", *groups], check=True, stdout=header)

    binary = work / "sync"
    for flags in ([], ["-DREFUSE_LAUNCH"]):
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-pthread",
                        "-I", CORE / "runtime", "-I", work, *flags, HERE / "main.c",
                        CORE / "runtime/sync.c", "-o", binary], check=True)
        subprocess.run([binary], check=True)
        attempted = subprocess.run([binary, "foreign"])
        assert attempted.returncode == (70 if flags else 0), attempted
    print("Joined typed outcomes, shared updates, cancellation and launch refusal passed")


if __name__ == "__main__":
    replay(workers)
