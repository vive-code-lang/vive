"""Run maintained-service, working-change and deliberate regression checks."""
from pathlib import Path
import subprocess
import tempfile
import time

from .fixture import HERE, build, seed
from .oracle import check


def grade(language, work, cache, probe, baseline=False):
    start = time.monotonic()
    binary, result = build(language, work, cache)
    if result["exit"]:
        report = dict(failure="build", diagnostic=result["stderr"] or result["stdout"])
    else:
        with tempfile.TemporaryDirectory(dir=cache) as data:
            report = check(binary, Path(data), probe, baseline)
    return dict(seconds=time.monotonic() - start, build=result, **report)


def mutations(language):
    if language == "vive":
        write = "file = &store.file;\n  invoke os_write_pending(file,packet,written,error)?;"
        return {
            "sync": ("journal/journal.vive", write,
                     f"opcode = packet.u8[3]?;\n  {write}\n"
                     "  if opcode == 6 { pack(receipt,written); return; }"),
            "restart": ("wire/wire.vive", "guard kind == 2 || kind == 3 || kind == 6;",
                            "guard kind == 2 || kind == 3;"),
        }
    return {
        "sync": ("journal/journal.rs", "sync(&self.file)?;\n        self.table.apply",
                 "if h.op != 6 { sync(&self.file)?; }\n        self.table.apply"),
        "restart": ("journal/journal.rs", "matches!(h.op, 2 | 3 | 6)", "matches!(h.op, 2 | 3)"),
    }


def controls(language, scratch, probe):
    work = scratch / language
    seed(language, work)
    cache = scratch / (language + "-cache")
    cache.mkdir()
    yield "baseline", None, grade(language, work, cache, probe, baseline=True)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / (language + ".patch")], cwd=work, check=True)
    yield "reference", None, grade(language, work, cache, probe)
    for stage, (file, old, new) in mutations(language).items():
        path = work / file
        src = path.read_text()
        path.write_text(src.replace(old, new))
        name = "skip-sync" if stage == "sync" else "reject-replay"
        result = grade(language, work, cache, probe)
        path.write_text(src)
        if stage == "sync" and language == "vive":
            yield name, "build", result
            if "expected SyncedWrite, found Written" not in result.get("diagnostic", ""):
                raise ValueError("the compiler did not reject the unsynchronized receipt")
        else:
            yield name, stage, result
