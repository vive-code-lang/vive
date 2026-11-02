#!/usr/bin/env python3
"""Recount frozen FFmpeg source extents with their original line and token conventions."""
import argparse
from functools import lru_cache
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import urllib.request

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[5]))
from benchmarks.tokenizer import load_tokenizer, select_environment

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def extent(data, lines):
    if lines:
        first, last = lines
        return "".join(data.splitlines(keepends=True)[first - 1:last])
    return data


def measures(parts, join):
    if join is not None:
        parts = [join.join(parts)]
    result = {"bytes": sum(len(s.encode()) for s in parts),
              "lines": sum(len(s.splitlines()) for s in parts),
              "words": sum(len(s.split()) for s in parts)}
    for name in ("o200k_base", "cl100k_base"):
        encoder = load_tokenizer().get_encoding(name)
        result[name] = sum(len(encoder.encode(s, disallowed_special=())) for s in parts)
    return result


def refusal_edits(before, after):
    original, rewritten = Counter(before.splitlines()), Counter(after.splitlines())
    return {"sites":sum(n for line,n in (rewritten-original).items() if line.rstrip().endswith("?")),
            "removed_blocks":sum(n for line,n in (original-rewritten).items()
                                 if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*:", line)),
            "bytes_saved":len(before.encode())-len(after.encode())}


class Sources:
    def __init__(self, inventory, repo, ffmpeg, scratch):
        self.entries = inventory
        self.repo, self.ffmpeg, self.scratch = repo, ffmpeg, scratch

    @lru_cache(maxsize=None)
    def text(self, key):
        src = self.entries[key]
        if "diff_additions" in src:
            patch = self.text(src["diff_additions"])
            section = patch.split("+++ b/" + src["path"] + "\n", 1)[1].split("--- a/", 1)[0]
            return "".join(line[1:] for line in section.splitlines(keepends=True)
                           if line.startswith("+") and not line.startswith("+++"))
        if "pieces" in src:
            data = "".join(extent(self.text(p[0]), p[1] if len(p) > 1 else None) for p in src["pieces"])
            if src.get("remove_diff_prefix"):
                return "".join(line.removeprefix("+") for line in data.splitlines(keepends=True))
            return data
        if "base" in src:
            with tempfile.TemporaryDirectory(dir=self.scratch) as temp:
                tree = Path(temp)
                path = tree / src["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(self.text(src["base"]))
                for patch in src.get("patches", []):
                    if src.get("single_file_patch"):
                        delta = tree / "change.patch"
                        dest = tree / "patched.vive"
                        delta.write_text(self.text(patch))
                        subprocess.run(["patch", "-s", "-o", dest, path, delta], check=True)
                        dest.replace(path)
                        continue
                    subprocess.run(["git", "apply", "--whitespace=nowarn", "--include=" + src["path"], "-"],
                                   input=self.text(patch), text=True, cwd=tree, check=True,
                                   env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent)))
                result = path.read_text()
            if "lowering" in src:
                namespace = {}
                exec(compile(self.text(src["lowering"]), self.entries[src["lowering"]]["path"], "exec"), namespace)
                result = namespace["lower"](result)
            return result
        if "retained" in src:
            return (HERE / src["retained"]).read_bytes().decode("utf-8")
        if src["project"] == "Vive":
            return subprocess.check_output(["git", "-C", self.repo, "show",
                src["public_revision"] + ":" + src["path"]]).decode()
        if self.ffmpeg:
            return (self.ffmpeg / src["path"]).read_bytes().decode("utf-8")
        target = self.scratch / src["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        url = f'https://raw.githubusercontent.com/FFmpeg/FFmpeg/{UPSTREAM}/{src["path"]}'
        with urllib.request.urlopen(url, timeout=30) as stream:
            target.write_bytes(stream.read())
        return target.read_bytes().decode("utf-8")


def recount(manifest, sources):
    records = []
    for record in manifest["records"]:
        fresh, supplemental = {}, {}
        for subject in record["subjects"]:
            parts = [extent(sources.text(p[0]), p[1] if len(p) > 1 else None) for p in subject["parts"]]
            if subject.get("strip_end_newline"):
                parts = [p.removesuffix("\n") for p in parts]
            counts = refusal_edits(*parts) if subject.get("compare_refusal_edits") else measures(parts, subject.get("join"))
            for field, (metric, expected) in subject["fields"].items():
                actual = counts[metric]
                if actual != expected:
                    raise ValueError(f'{record["path"]} {field}: measured {actual}, archived {expected}')
                fresh[field] = actual
            for field, metric in subject.get("new_measures", {}).items():
                supplemental[field] = counts[metric]
        records.append({"path": record["path"], "revision": record["revision"],
                        "indexed_values": record["indexed_values"], "additional_recounted": record["additional_recounted"],
                        "recounted": fresh, "fresh_only": supplemental,
                        "archived": record.get("archived", {}), "existing_studies": record.get("existing_studies", []),
                        **({"additional_archived":record["additional_archived"]} if record.get("additional_archived") else {})})
    return {"study": "ffmpeg-authoring-release-source", "tiktoken": load_tokenizer().__version__,
            "tokenizers": ["o200k_base", "cl100k_base"], "records": records,
            "indexed_values": sum(r["indexed_values"] for r in records),
            "indexed_recounted": sum(len(r["recounted"]) - len(r["additional_recounted"]) for r in records),
            "indexed_remaining_by_kind": {kind: sum(value["classification"] == kind for r in records
                for value in r["archived"].values()) for kind in sorted({v["classification"] for r in records
                for v in r["archived"].values()})},
            "additional_original_fields": sum(len(r["additional_recounted"]) for r in records),
            "additional_archived_fields": sum(len(r.get("additional_archived", {})) for r in records),
            "recounted_fields": sum(len(r["recounted"]) for r in records),
            "records_with_recount": sum(bool(r["recounted"]) for r in records)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--ffmpeg-source", type=Path, help="unmodified FFmpeg 8.1.1 source checkout")
    p.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"),
                   help="Python environment containing tiktoken for the source recount")
    p.add_argument("--evidence-only", action="store_true", help="read the published source qualification")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.evidence_only:
        report = {"study": "ffmpeg-authoring-release-source", "mode": "retained evidence",
                  "observation": json.loads((HERE / "qualification.json").read_text())}
    else:
        select_environment(args.tokenizer_env)
        manifest = json.loads((HERE / "inventory.json").read_text())
        source = args.ffmpeg_source
        if source is None:
            common = Path(subprocess.check_output(["git", "-C", args.repo, "rev-parse",
                "--path-format=absolute", "--git-common-dir"], text=True).strip())
            cached = common.parent / ".research-cache/ffmpeg" / ("FFmpeg-" + UPSTREAM)
            if cached.is_dir():
                source = cached
        with tempfile.TemporaryDirectory(prefix="vive-release-source-") as temp:
            report = recount(manifest, Sources(manifest["sources"], args.repo, source, Path(temp)))
    data = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        args.out.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
