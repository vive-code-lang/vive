"""Count the staged or released recode sources without charging imported code twice."""
import argparse
from difflib import SequenceMatcher
from importlib.metadata import version
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

import tiktoken

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from source_cost import counter


BASE = "96ea31c750120416e6613cf03032dc5e7f2fca1e"
HOST_BASE = "fc09155c15ee972453a04eae1f4735a66183d631"
RESOLVER = "fd81f5b02fef3a5db15748f1612365a416aa9b8a"
PORT = "ports/ffmpeg/"
BINDINGS = ("transcode/media.vive", "encode/codec.vive")
PIPELINE = ("recode/driver.vive", "recode/stages.vive")
ENC = [tiktoken.get_encoding(n) for n in ("o200k_base", "cl100k_base")]
PROC = re.compile(r"^(?:private )?proc (\w+)\b[^\n]*\n.*?^end(?:\n|$)", re.M | re.S)


def tokens(*texts):
    row = counter(ENC, "", texts)
    return {k: v for k, v in row.items() if k != "source"}


def subtract(left, right):
    return {k: v - right[k] for k, v in left.items()}


def total_delta(changes):
    return {k: {unit: sum(row[k][unit] for row in changes.values())
                for unit in ("bytes", "o200k_base", "cl100k_base")}
            for k in ("added_chunks", "removed_chunks", "net")}


def source(ref, path):
    return subprocess.check_output(["git", "show", f"{ref}:{path}"]).decode()


def procedures(src):
    return {m[1]: m[0] for m in PROC.finditer(src)}


def diff(before, after):
    old, new = before.splitlines(keepends=True), after.splitlines(keepends=True)
    added, removed = [], []
    for tag, a, b, c, d in SequenceMatcher(a=old, b=new, autojunk=False).get_opcodes():
        if tag != "equal":
            if c != d:
                added.append("".join(new[c:d]))
            if a != b:
                removed.append("".join(old[a:b]))
    return {"before": tokens(before), "after": tokens(after), "net": subtract(tokens(after), tokens(before)),
            "added_chunks": tokens(*added), "removed_chunks": tokens(*removed)}


def staging(tar, base):
    with tarfile.open(tar) as archive:
        files = {p: archive.extractfile(PORT + p).read().decode() for p in (*PIPELINE, "recode/bindings.vive")}
        bridge = archive.extractfile("bridge-additions.vive").read().decode()
    header = "import storage\n"
    reused = header + "\n"
    modules = {}
    old_routines = []
    for path, stem in zip(BINDINGS, ("dec_raw_", "enc_raw_"), strict=True):
        old = source(base, PORT + path)
        renamed = re.sub(r"\braw_(\w+)", stem + r"\1", old.removeprefix(header).lstrip()) + "\n"
        reused += renamed
        before, after = procedures(old), procedures(renamed)
        same = [n for n in before if before[n] == after[n]]
        modules[path] = {"whole_original": tokens(old), "as_assembled_section": tokens(renamed),
                         "verbatim_procedures": same, "private_call_rename_only": [n for n in before if n not in same],
                         "verbatim_resource_declarations": len(re.findall("^resource ", old, re.M)),
                         "renamed_foreign_declarations": len(re.findall("^private foreign ", old, re.M))}
        old_routines.extend(before.values())
    old_routines += [p for module in ("transcode/driver.vive", "encode/driver.vive")
                     for p in procedures(source(base, PORT + module)).values()]
    assert reused + bridge == files["recode/bindings.vive"]
    added = [bridge, *(files[p] for p in PIPELINE)]
    return {"input_archive": str(tar), "assembled_files": {p: tokens(s) for p, s in files.items()},
            "whole_trio": tokens(*files.values()), "inherited_section": tokens(reused),
            "inherited_modules": modules, "new_bridge": tokens(bridge), "new_bridge_driver_stages": tokens(*added),
            "whole_procedures_duplicated_in_added_files": [n for s in added for n, p in procedures(s).items()
                                                         if p in old_routines]}


def checked(base, load):
    old = [source(base, PORT + p) for p in BINDINGS]
    new = [load(p) for p in (*BINDINGS, *PIPELINE)]
    bindings = {}
    by_name = {n: s for module in new for n, s in procedures(module).items()}
    seen, todo = set(), ["recode_mpeg4"]
    while todo:
        n = todo.pop()
        if n in seen or n not in by_name:
            continue
        seen.add(n)
        todo.extend(re.findall(r"^\s*call (\w+)", by_name[n], re.M))
    for path, before, after in zip(BINDINGS, old, new[:len(BINDINGS)], strict=True):
        previous, current = procedures(before), procedures(after)
        retained = [n for n, s in previous.items() if current.get(n) == s]
        bindings[PORT + path] = {**diff(before, after),
            "verbatim_prior_procedures": retained,
            "reached_verbatim_procedures": [n for n in retained if n in seen],
            "modified_or_removed_prior_procedures": [n for n in previous if n not in retained],
            "added_procedures": [n for n in current if n not in previous]}
    return {"driver_protocol": {p: tokens(load(p)) for p in PIPELINE},
            "bindings": bindings, "prior_bindings_once": tokens(*old), "full_checked_sources_once": tokens(*new),
            "incremental_checked": subtract(tokens(*new), tokens(*old))}


def product(ref, base, host_base, compiler, resolver_commits):
    def changes(paths, before_ref, after_ref):
        rows = {}
        for path in paths:
            before = source(before_ref, path) if subprocess.check_output(
                ["git", "ls-tree", "-r", "--name-only", before_ref, "--", path]) else ""
            rows[path] = diff(before, source(after_ref, path))
        return rows

    runtime = ("recode/host.c", "recode/host.h", "encode/native.h", "encode/host.c", "transcode/host.c")
    resolver = ["core/Vive/Values/" + n + ".lean" for n in ("Check", "Syntax")]
    final_resolver = changes(resolver, resolver_commits[0] + "^", resolver_commits[-1])
    native = changes([PORT + p for p in runtime], host_base, ref)
    io = changes([PORT + p for p in ("media_io.c", "media_io.h", "remux/host.c")], host_base, ref)
    wiring = changes([PORT + "encode/command.c", PORT + "build.py"], host_base, ref)
    return {"application_revision": ref, "native_base_revision": host_base,
            **checked(base, lambda path: source(ref, PORT + path)),
            "native_bridge": native, "shared_media_input": io, "command_and_build": wiring,
            "group_deltas": {"native_bridge": total_delta(native), "shared_media_input": total_delta(io),
                             "command_and_build": total_delta(wiring)},
            "compiler_revision": compiler, "compiler_implementation": {
                rev: changes(resolver, rev + "^", rev) for rev in resolver_commits},
            "resolver_final_vs_initial": total_delta(final_resolver),
            "compiler_test": tokens(source(RESOLVER, "core/bench/foreign/private_names.py"))}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", default=BASE)
    p.add_argument("--host-base", default=HOST_BASE)
    p.add_argument("--compiler", default=RESOLVER)
    p.add_argument("--resolver-change", action="append", help="an attributable resolver commit; repeat for repairs")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--scratch", type=Path, help="retained scratch input tarball")
    group.add_argument("--gate", type=Path, help="frozen first gate source tree, before the input-origin repair")
    group.add_argument("--app", help="frozen production application Git revision")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if args.scratch:
        data = staging(args.scratch, args.base)
    elif args.gate:
        data = {"source_tree": str(args.gate), **checked(args.base, lambda p: (args.gate / PORT / p).read_text())}
    else:
        data = product(args.app, args.base, args.host_base, args.compiler, args.resolver_change or [RESOLVER])
    report = {"base_revision": args.base, "tiktoken": version("tiktoken"), **data}
    args.out.write_text(json.dumps(report, indent=2) + "\n")
