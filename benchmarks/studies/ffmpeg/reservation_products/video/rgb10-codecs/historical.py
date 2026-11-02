"""Associate each saved instruction count with its source, placement and registered film."""
import gzip
import json
import statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODECS = ("r210", "r10k", "avrp")


def observations():
    late = json.loads(gzip.decompress((HERE / "original-measurements.json.gz").read_bytes()))
    early = json.loads(gzip.decompress((HERE / "original-witnesses.json.gz").read_bytes()))
    result = []
    def add(series, label, origin, arm, counts):
        for job, value in counts.items():
            mode, codec = job.split("-")
            result.append({"series": series, "label": label, "origin": origin, "arm": arm,
                           "mode": mode, "kind": CODECS.index(codec), "historical_Ir": value})
    for key, value in early["first_resident"].items():
        origin, role, job = key.split("/")
        arm = {"stock": "stock", "external": "frozen-released", "local": "frozen-local"}[role]
        add("first-resident", key, origin, arm, {job: value["instructions"]})
    for name, record in early["early_trials"].items():
        origin = "git" if "git" in name else "official"
        variant = name.split("-")[0]
        if name.endswith("one-member") or name.endswith("git-only"):
            arm = "public375-one-member"
        elif any(tag in name for tag in ("public375", "db7", "fdb")):
            # The original fdb, db7 and public375 full direct archives are
            # byte-identical, including all eight members. The one-member control
            # installs only the decoder object in the frozen direct-loop archive.
            arm = "public375-" + variant
        else:
            arm = "frozen-" + variant
        add("direct-compiler", name, origin, arm, record["instructions"])
    for name, record in late["instructions"].items():
        variant, role = name.split("-", 1)
        arm = "public375-one-member" if role == "one-member" else role + "-" + variant
        add("compact-and-helpers", name, "official", arm, record["instructions"])
    return result


def compare(counters):
    by_cell = {(r["origin"], r["arm"], r["mode"], r["kind"]): r["Ir"] for r in counters}
    rows = []
    for old in observations():
        key = old["origin"], old["arm"], old["mode"], old["kind"]
        if key in by_cell:
            fresh = by_cell[key]
            rows.append(dict(old, reissued_Ir=fresh, delta_Ir=fresh - old["historical_Ir"]))
    return rows


def original_clock():
    report = json.loads(gzip.decompress((HERE / "original-measurements.json.gz").read_bytes()))
    groups = {}
    for row in report["intervals"]:
        groups.setdefault((row["origin"], row["arm"]), []).append(row)
    for (origin, arm), rows in groups.items():
        for name in ("thread_ns", "elapsed_ns"):
            value = statistics.median(row[name] / row["frames"] for row in rows)
            if value != report["medians"][origin + "/" + arm + "/" + name + "_per_frame"]:
                raise ValueError((origin, arm, name))
    return {"processes": len(report["intervals"]), "timed_frames": sum(r["frames"] for r in report["intervals"]),
            "physical_programs": len(groups), "regraded_medians": 2 * len(groups)}
