#!/usr/bin/env python3
"""Recount original editor exchanges and invocation templates at their actual message boundaries."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.tokenizer import python_command, select_environment
from benchmarks.studies.surface.history_source import historical_view
from benchmarks.studies.surface.source_tokenizer import count_documents

ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
SPEC = "docs/spec/results/"
RESEARCH = "docs/research/results/"
PROVIDER = RESEARCH + "provider-bound-edits/"
PROVIDER_CAPTURES = (PROVIDER + "costs.json", PROVIDER + "rechecks/recheck-matched.json",
                     PROVIDER + "compiled/compiled-matched.json")
CONTEXT_CAPTURES = ("surface-context-cost", "surface-context-dependencies", "surface-context-formats")
EXPORT_CAPTURES = ("public-costs", "public-costs-deferred")
STUDIES = {"provider": "surface-provider-edit-payloads", "editor": "surface-early-editor-exchanges",
           "exports": "surface-export-invocation-tokens"}


def checked(name, actual, expected):
    if actual != expected:
        raise ValueError(f"{name}: measured {actual!r}, retained {expected!r}")
    return actual


def compact(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False)


def provider(original):
    result = {}
    for path in (PROVIDER_CAPTURES if original else PROVIDER_CAPTURES[-1:]):
        captured = json.loads((ROOT / path).read_text())["payloads"]
        selected = captured if original else dict(list(captured.items())[:2])
        docs = {key + "/" + name: parts for key, row in selected.items() for name, parts in row["parts"].items()}
        encoded = count_documents(docs)
        rows = {}
        for key, row in selected.items():
            sizes = {name: sum(len(part.encode()) for part in parts) for name, parts in row["parts"].items()}
            counts = {}
            for codec, values in encoded.items():
                parts = {name: values[key + "/" + name] for name in row["parts"]}
                parts["exchange_subtotal"] = parts["requests"] + parts["replies"]
                parts["source_subtotal"] = parts["surface_source"] + parts["provider_source"] + parts["foreign_test_adapter"]
                parts["total_disclosed"] = parts["exchange_subtotal"] + parts["source_subtotal"]
                counts[codec] = checked(path + "/" + key, parts, row["counts"][codec])
            rows[key] = dict(bytes=checked(key, sizes, row["bytes"]), counts=counts)
        result[path] = rows
    return result


def common_source(revision, task):
    paths = [task["library"], *task.get("library_dependencies", [])] if "library" in task else []
    return "\n".join(subprocess.check_output(["git", "-C", ROOT, "show", revision + ":" + path], text=True)
                     for path in paths)


def editor_capture(name, original):
    retained = json.loads((ROOT / (SPEC + name + ".json")).read_text())
    source = retained.get("git_base") or retained["counting_provenance"]["commit"]
    tasks = retained["tasks"] if original else retained["tasks"][:1]
    formatted = name.endswith("formats")
    documents = {}
    sizes = {}
    for task in tasks:
        key = task["id"] + "/"
        exchanges = task["exchanges"] if formatted else {"full": task["full"], "selected": task["selected"]}
        for mode, parts in exchanges.items():
            documents[key + mode] = [compact(part) for part in parts]
        documents[key + "provider"] = [common_source(source, task)]
        if formatted:
            sizes[task["id"]] = {mode: len(compact(exchanges[mode][-1]).encode()) for mode in task["reply_bytes"]}
        else:
            documents[key + "first-reply"] = [compact(task["selected"][1])]
            documents[key + "full-reply"] = [compact(task["full"][1])]
    encoded = count_documents(documents)
    output = {}
    for task in tasks:
        key = task["id"] + "/"
        rows = {}
        for codec, values in encoded.items():
            floor = values[key + "provider"]
            if formatted:
                tokens = {mode: values[key + mode] for mode in task["exchanges"]}
                full = tokens["full"]
                counts = dict(tokens=tokens, ratios_to_full={mode: n/full for mode,n in tokens.items() if mode != "full"},
                              auto_to_structured=tokens["auto"]/tokens["structured"], shared_provider_source=floor,
                              cold_auto_to_full=(tokens["auto"]+floor)/(full+floor))
            else:
                full, selected = values[key+"full"], values[key+"selected"]
                counts = dict(full=full, selected=selected, ratio=round(selected/full,6),
                              first_reply=values[key+"first-reply"], full_reply=values[key+"full-reply"],
                              shared_provider_source=floor, cold_full=full+floor, cold_selected=selected+floor,
                              cold_ratio=round((selected+floor)/(full+floor),6))
            rows[codec] = checked(name + "/" + task["id"], counts, task["counts"][codec])
        item = {"counts": rows}
        if formatted:
            item["reply_bytes"] = checked(task["id"], sizes[task["id"]], task["reply_bytes"])
        output[task["id"]] = item
    return output


def api_output():
    record = json.loads((ROOT / (SPEC + "surface-authoring.json")).read_text())["api_retrieval"]
    revision = "55facdce06a7eb3b44ac87f45387f957346b54c1"
    with historical_view(ROOT, revision, ("surface",)) as tree:
        command = [*python_command(), tree / "surface/vive", "api", tree / record["source"]]
        documents = {label: [subprocess.check_output([*command, *arguments], cwd=tree, text=True)]
                     for label,arguments in (("all_exports", ()), ("selected_export", ("--entry",record["selected_entry"])))}
    return checked("scalar CLI retrieval", count_documents(documents), record["output_tokens"])


def editor(original):
    rows = {name: editor_capture(name, original) for name in CONTEXT_CAPTURES}
    rows["scalar-api-output"] = api_output()
    return rows


def exports(original):
    result = {}
    for name in (EXPORT_CAPTURES if original else EXPORT_CAPTURES[-1:]):
        retained = json.loads((ROOT / (RESEARCH + "export-groups/" + name + ".json")).read_text())
        commands = {row["label"]: row for row in retained["commands"]}
        groups = {}
        for group in retained["groups"]:
            if group["iteration"] != 0:
                continue
            key = "-".join(group[k] for k in ("family", "calls", "treatment"))
            parts = []
            for label in group["commands"]:
                if label.endswith("-emit"):
                    row = commands[label]
                    parts.extend((json.dumps(row["argv"],separators=(",",":")), row.get("stdout","")))
            groups[key] = parts
        result[name] = checked(name, count_documents(groups), retained["token_templates"])
    revision = "f501a8f7b4a6f0a69fc01ff037292eee2adafa6e"
    with historical_view(ROOT, revision, ("surface", "docs/research/results", "ports/ffmpeg/av1_obu")) as tree:
        script = tree / "surface/tests/libraries/borrowed-bytes/av1/costs/source_counts.py"
        account = json.loads(subprocess.check_output([*python_command(),script],cwd=tree,text=True))
        baseline = json.loads((tree / (RESEARCH + "borrowed-byte-calls/header-source-counts.json")).read_text())
        result["av1-header-source-and-invocations"] = checked("AV1 header account", account["counts"], baseline["counts"])
        provider_tokens = count_documents({"common_provider": [(tree / "ports/ffmpeg/av1_obu/header.vive").read_text()]})
        result["av1-header-provider"] = {codec: checked("AV1 common provider", row["common_provider"],
            account["counts"][codec]["common_provider"]) for codec,row in provider_tokens.items()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=STUDIES)
    parser.add_argument("--original", action="store_true", help="all retained command and editor captures")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"))
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix="vive-disclosure-")) as name:
        directory = Path(name).resolve()
        directory.mkdir(exist_ok=True,parents=True)
        data = dict(study=STUDIES[args.family], tokenizer="tiktoken 0.12.0",
                    original=args.original, measurements={"provider":provider,"editor":editor,"exports":exports}[args.family](args.original))
        text = json.dumps(data,indent=2) + "\n"
        (directory/"result.json").write_text(text)
        print(text,end="")


if __name__ == "__main__":
    main()
