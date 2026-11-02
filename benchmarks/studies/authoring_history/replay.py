"""Recount the exact source and serialized editor inputs retained by the original studies."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from benchmarks.tokenizer import load_tokenizer, select_environment
ENCODINGS = ("cl100k_base", "o200k_base")
PUBLIC = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"


def git_text(ref):
    return subprocess.check_output(["git", "-C", ROOT, "show", ref]).decode()


def counts(source):
    return {"bytes": len(source.encode()), "lines": len(source.splitlines()),
            **{name: len(load_tokenizer().get_encoding(name).encode(source, disallowed_special=())) for name in ENCODINGS}}


def selected_text(item):
    data = git_text(item["source"]) if "file" not in item else (HERE / "sources" / item["file"]).read_text()
    declarations = item.get("declarations") or ([item["declaration"]] if "declaration" in item else [])
    if declarations:
        found = []
        for label in declarations:
            pattern = r"^(?:private )?(?:proc|table) " + re.escape(label) + r"\b.*?^end[^\S\n]*\n"
            found.append(re.search(pattern, data, re.MULTILINE | re.DOTALL))
        begin, end = found[0].start(), found[-1].end()
        if item.get("trailing_blank") and data[end:end + 1] == "\n":
            end += 1
        data = data[begin:end]
    if item.get("strip_comments"):
        data = re.sub(r"[ \t]+#[^\n]*", "", data)
    return data


def source_costs(study, evidence):
    rows = []
    for item in evidence["inputs"]:
        text = selected_text(item)
        observed = counts(text)
        if "words" in item.get("expected", {}):
            observed["words"] = len(text.split())
        expected = item.get("expected", {})
        if any(observed[key] != value for key, value in expected.items()):
            raise ValueError((item["name"], observed, expected))
        rows.append({"name": item["name"], "source": item["source"], **observed})
    summaries = []
    lookup = {row["name"]: row for row in rows}
    for group in evidence.get("groups", []):
        total = {key: sum(lookup[name][key] for name in group["inputs"])
                      - sum(lookup[name][key] for name in group.get("subtract", []))
                 for key in ("bytes", "lines", *ENCODINGS)}
        if any(total[key] != value for key, value in group.get("expected", {}).items()):
            raise ValueError((group["name"], total, group["expected"]))
        summaries.append({"name": group["name"], **total})
    return {"study": study, "tokenizer": load_tokenizer().__version__, "rows": rows, "groups": summaries,
            "archived_source_rows": evidence.get("archived_source_rows", [])}


def editor():
    ref = PUBLIC + ":docs/research/results/provider-bound-edits/selected-context.json"
    original = json.loads(git_text(ref))
    rows = []
    for case in original["cases"]:
        inputs = case["payloads"]
        for name in ENCODINGS:
            encode = load_tokenizer().get_encoding(name)
            n = lambda value: len(encode.encode(value, disallowed_special=()))
            totals = {key: n(value["request"]) + n(value["reply"]) for key, value in inputs.items()}
            totals.update(surface_source=sum(map(n, case["surface_sources"].values())),
                          provider_source=sum(map(n, case["provider_sources"].values())),
                          foreign_test_adapter=n(case["foreign_test_adapter"]))
            totals["full_disclosure"] = sum(totals[k] for k in ("basic", "surface_source", "provider_source", "foreign_test_adapter"))
            totals["selected_with_full_provider"] = sum(totals[k] for k in ("selected", "provider_source", "foreign_test_adapter"))
            if totals != case["counts"][name]:
                raise ValueError((case["id"], name, totals, case["counts"][name]))
            rows.append({"case": case["id"], "tokenizer": name, **totals})
    overall = {name: {key: sum(row[key] for row in rows if row["tokenizer"] == name)
                      for key in ("full_disclosure", "selected_with_full_provider")} for name in ENCODINGS}
    return {"study": "provider-editor-context", "source": ref, "rows": rows, "content_subtotals": overall,
            "scope": "Serialized inspection requests and replies and the retained source values. These are content-token counts."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    data = json.loads((HERE / "sources.json").read_text())
    parser.add_argument("study", choices=[*data, "provider-editor-context"])
    parser.add_argument("--evidence-only", action="store_true", help="read retained source and editor counts")
    parser.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"),
                        help="Python environment containing tiktoken for the source recount")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.evidence_only:
        if args.study == "provider-editor-context":
            original = json.loads(git_text(PUBLIC + ":docs/research/results/provider-bound-edits/selected-context.json"))
            evidence = {case["id"]: case["counts"] for case in original["cases"]}
        else:
            evidence = data[args.study]
        report = {"study": args.study, "mode": "retained evidence", "observations": evidence}
    else:
        select_environment(args.tokenizer_env)
        report = editor() if args.study == "provider-editor-context" else source_costs(args.study, data[args.study])
    encoded = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
