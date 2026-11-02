"""Recount the frozen container and codec sources using their original row boundaries."""
import io
import json
import os
import re
import subprocess
import sys
import tarfile

from accounting import same

FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CONTAINERS = {"avi": "6026dac2b19fe0fdc0f434d86907b5203c670a94",
              "aiff": "f3faab246719a6698e98719080fc0b1707ba3acf"}
COUNTERS = {"original": "67e0ba03f", "mapped": "54993b463",
            "tabulated": "54993b463", "flac": "e3503e39e"}
SPELLING = "54993b463"
IMA = "ddf64bbe7"


def git_text(root, revision, path):
    return subprocess.check_output(["git", "-C", root, "show", f"{revision}:{path}"]).decode()


def containers(root, count):
    result = {}
    for family, revision in CONTAINERS.items():
        prefix = f"ports/ffmpeg/{family}/"
        path = prefix + "source-cost.json"
        retained = json.loads(git_text(root, revision, path))
        groups = {}
        for name, group in retained["groups"].items():
            rows = {}
            for file, expected in group["files"].items():
                source = git_text(root, revision, prefix + file)
                rows[file] = {**count(source), "lines": len(source.splitlines())}
                same(rows[file], expected, expected)
            total = {key: sum(row[key] for row in rows.values()) for key in group["total"]}
            same(total, group["total"], group["total"])
            groups[name] = {"files": rows, "total": total}
        result[family] = {"revision": revision, "receipt": path, "groups": groups}
    return {"metric": "Static bytes, lines and tokenizer counts per file and container group.",
            "executed": result}


def extract(root, revision, paths, directory):
    data = subprocess.check_output(["git", "-C", root, "archive", revision, "--", *paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(directory, filter="data")


def upstream_sources(cache, supplied, files):
    if supplied:
        return supplied.resolve()
    release = cache / ("FFmpeg-" + FFMPEG)
    if release.is_dir():
        return release
    from fetch_media import fetch
    saved = cache / "source-accounting" / FFMPEG
    for file in files:
        fetch(saved, (file, f"https://raw.githubusercontent.com/FFmpeg/FFmpeg/{FFMPEG}/{file}"))
    return saved


def early_counter(root, directory, upstream, edition, retained):
    revision = retained.get("vive_revision", edition)
    source_paths = [row["source"] for row in retained["rows"]
                    if row["source"].startswith(("ports/ffmpeg/", "core/"))]
    directory.mkdir(exist_ok=True)
    extract(root, revision, source_paths, directory)
    extract(root, edition, ["ports/ffmpeg/source_cost.py", "ports/ffmpeg/reference.py"], directory)
    port = directory / "ports/ffmpeg"
    env = {**os.environ, "PYTHONPATH": os.pathsep.join((str(port), os.environ.get("PYTHONPATH", "")))}
    fresh = json.loads(subprocess.check_output([sys.executable, "-B", port/"source_cost.py",
                       "--upstream", upstream], cwd=directory, env=env))
    observed = {row["source"]: row for row in fresh["rows"]}
    expected = {row["source"]: row for row in retained["rows"]}
    same(observed, expected, expected)
    return {"source_revision": revision, "counter_revision": edition, "rows": [observed[row["source"]] for row in retained["rows"]]}


def exits_only(before, after):
    procedure = re.compile(r"^(?:private )?proc (\w+) ")
    headers = {match[1]: line for line in after.splitlines(keepends=True)
               if (match := procedure.match(line))}
    return "".join(headers[match[1]] if (match := procedure.match(line)) else line
                   for line in before.splitlines(keepends=True))


def codecs(root, work, cache, upstream, count):
    receipts = {name: json.loads(git_text(root, edition, f"ports/ffmpeg/results/source-{name}.json"))
                for name, edition in COUNTERS.items()}
    files = sorted({row["source"] for report in receipts.values()
                    for row in report["rows"] if "lines_inclusive" in row})
    stock = upstream_sources(cache, upstream, files)
    result = {name: early_counter(root, work/name, stock, edition, receipts[name])
              for name, edition in COUNTERS.items()}

    spelling = json.loads(git_text(root, SPELLING, "ports/ffmpeg/results/source-spelling.json"))
    spelling_rows = {}
    for path, expected in spelling["files"].items():
        before = git_text(root, spelling["reference_revision"], path)
        after = git_text(root, SPELLING, path)
        variants = {"before": before, "after": after}
        if "exits_only" in expected:
            variants["exits_only"] = exits_only(before, after)
        rows = {name: count(variants[name]) for name in expected}
        same(rows, expected, expected)
        spelling_rows[path] = rows
    result["spelling"] = {"before": spelling["reference_revision"], "after": SPELLING, "files": spelling_rows}

    before = git_text(root, IMA, "ports/ffmpeg/results/ima/step-before.vive.txt")
    codec = git_text(root, IMA, "ports/ffmpeg/adpcm_ima.vive")
    after = re.search(r"^private table ima_step .*?^end\n", codec, re.MULTILINE | re.DOTALL)[0]
    rows = {name: {**count(text), "lines": len(text.splitlines())}
            for name, text in (("before", before), ("after", after))}
    receipt = json.loads(git_text(root, IMA, "ports/ffmpeg/results/ima/step-tokens.json"))
    same(rows, receipt["rows"], receipt["rows"])
    result["ima_step"] = {"revision": IMA, "rows": rows}
    return {"metric": "Static source bytes and tokens for whole files, named FFmpeg C ranges, exit spellings and the IMA table declaration.",
            "ffmpeg_revision": FFMPEG, "upstream_files": files, "executed": result}
