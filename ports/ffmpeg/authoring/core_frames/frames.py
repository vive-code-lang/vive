# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Transcribe retained Core procedures as logical Surface and compare their checked SSA."""
import argparse
from itertools import groupby
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
BINARY = {"add": "+%", "sub": "-%", "mul": "*%", "and": "&", "or": "|", "xor": "^"}
COMPARE = {"lt": "<", "le": "<=", "eq": "=="}
NAME = re.compile(r"[A-Za-z_]\w*\Z")
SCALAR = re.compile(r"[A-Za-z_]\w*|[0-9]+|0[xX][0-9a-fA-F]+")


def restore_modules(revision, requested, directory):
    """Read the selected import closure from one Git revision into scratch."""
    repo = CORE.parent
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", revision + "^{commit}"], cwd=repo, text=True).strip()
    names = [p.relative_to(repo) if p.is_absolute() else p for p in requested]
    pending = list(names)
    seen = set()
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as objects:
        try:
            while pending:
                name = Path(os.path.normpath(pending.pop()))
                if name in seen:
                    continue
                if name.is_absolute() or ".." in name.parts:
                    raise ValueError(f"import escapes the retained tree: {name}")
                seen.add(name)
                objects.stdin.write(f"{commit}:{name.as_posix()}\n".encode())
                objects.stdin.flush()
                entry = objects.stdout.readline().split()
                if len(entry) != 3 or entry[1] != b"blob":
                    raise ValueError(f"{commit} has no source file {name}")
                source = objects.stdout.read(int(entry[2])).decode()
                objects.stdout.read(1)
                lines = source.splitlines(keepends=True)
                for i, line in enumerate(lines):
                    match = re.fullmatch(r'\s*import\s+(?:"([^"]+)"|([^#\s]+))\s*(#.*)?', line.rstrip())
                    if not match:
                        continue
                    dependency = match[1] or match[2]
                    if dependency == "storage":
                        # 06aa83041 retired this directive when storage operations became ordinary Core.
                        lines[i] = (match[3] or "") + "\n"
                    elif dependency.endswith(".vive"):
                        pending.append(name.parent / dependency)
                target = directory / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("".join(lines))
        finally:
            objects.stdin.close()
    return [directory / name for name in names]


def read_modules(paths, lake):
    command = [lake, "env", "lean", "--run", HERE / "SourceWords.lean", *paths]
    result = subprocess.run(command, cwd=CORE, stdout=subprocess.PIPE, text=True, check=True)
    return [json.loads(line) for line in result.stdout.splitlines()]


def parameter_list(fields):
    groups = groupby(fields, key=lambda field: field[1:])
    return ", ".join(mode + " ".join(name for name, _, _ in group) + ":" + ty
                     for (ty, mode), group in groups)


def edge(words, live):
    return (live if "=" in words else set()) | (set(words) - {"=", "-"})


def signature(words, rows):
    pos = words.index("proc")
    modifiers, name = words[:pos], words[pos + 1]
    arguments, yes, no = (words.index(key) for key in ("in", "ok", "err"))
    fields = []
    by_value = False
    for token in words[arguments + 1:yes]:
        if token == "-":
            continue
        if token == "val":
            by_value = True
            continue
        field, sep, ty = token.partition(":")
        absent = field.endswith("?")
        field = field.removesuffix("?")
        if not sep or not NAME.fullmatch(field) or ty == "vacant":
            raise ValueError(f"{name}: named typed places required, found {token!r}")
        fields.append((field, ty, absent, by_value))
        by_value = False
    live = {field for field, _, absent, _ in fields if not absent}
    success, failure = edge(words[yes + 1:no], live), edge(words[no + 1:], live)
    keep = success & failure & live
    # The physical interface grants mutable access. Keep it on formals that
    # are assigned or passed to a callee whose effects are unknown here.
    writes = set()
    for _, row in rows:
        body = row[1:] if row[0].endswith(":") else row
        if len(body) < 2:
            continue
        if body[0] in ("call", "move", "swap", "pack", "unpack"):
            writes.update(body[1:])
        elif body[0] == "divmod":
            writes.update(body[1:3])
        elif body[0] not in {*COMPARE, "jump", "return", "bytes.store", "bytes.write"}:
            writes.add(body[1])
    explicit = [f for f, _, _, _ in fields if f not in keep]
    success_fields = [f for f in explicit if f in success]
    failure_fields = [f for f in explicit if f in failure]
    vacant = [f for f, _, absent, _ in fields if absent]
    implied = [f for f in success_fields if f not in live]
    implied += [f for f in failure_fields if f not in live and f not in implied]
    names = [f for f, _, _, _ in fields]
    # Results at the end can be declared at their exits. Interleaved output
    # places retain their exact argument positions for existing callers.
    trailing = bool(vacant) and names[-len(vacant):] == vacant == implied
    args = []
    for f, ty, absent, value in fields:
        if trailing and absent:
            continue
        mode = "?" if absent else "val " if value else "take " if f not in keep else "edit " if f in writes else ""
        args.append((f, ty, mode))
    types = {f: ty for f, ty, _, _ in fields}
    prefix = " ".join([*modifiers, "fn", name, *words[pos + 2:arguments]])
    header = prefix + "(" + parameter_list(args) + ")"
    if success_fields:
        header += " -> " + ", ".join(f"{f}:{types[f]}" if trailing and f in vacant else f for f in success_fields)
    if failure_fields:
        header += " ! " + ", ".join(f"{f}:{types[f]}" if trailing and f in vacant and f not in success else f for f in failure_fields)
    return header, types


def arguments(words):
    groups = [[]]
    for word in words:
        if word == "(":
            groups.append([])
        elif word == ")":
            nested = groups.pop()
            groups[-1].append("group(" + ", ".join(nested) + ")")
        else:
            groups[-1].append(word)
    return ", ".join(groups[0])


def statement(row, types):
    label = []
    if row[0].endswith(":"):
        label, row = row[:1], row[1:]
    if not row:
        return label
    op, *args = row
    suffix = ""
    if op != "match":
        if "->" in args:
            i = args.index("->")
            args, suffix = args[:i], " -> " + ", ".join(args[i+1:])
        elif "else" in args:
            i = args.index("else")
            args, suffix = args[:i], " else " + args[i+1]
        elif args[-1:] == ["?"]:
            args, suffix = args[:-1], " ?"
    if op == "locals":
        pairs = [arg.replace("?:", ":").split(":", 1) for arg in args]
        types.update(pairs)
        text = "let " + parameter_list([(key, ty, "") for key, ty in pairs])
    elif op == "return" and args in (["ok"], ["err"]):
        text = "return" if args == ["ok"] else "fail"
    elif op == "jump":
        text = "goto " + args[0]
    elif op == "call":
        text = "invoke " + args[0] + "(" + arguments(args[1:]) + ")" + suffix
    elif op in COMPARE and all(SCALAR.fullmatch(arg) for arg in args):
        text = "guard " + f" {COMPARE[op]} ".join(args) + ("" if suffix == " ?" else suffix)
    elif op == "set" and not suffix and all(SCALAR.fullmatch(arg) for arg in args):
        text = f"{args[0]} = {args[1]}"
    elif op in BINARY and not suffix and all(SCALAR.fullmatch(arg) for arg in args):
        text = f"{args[0]} = {args[1]} {BINARY[op]} {args[2]}"
    elif op == "bytes.len" and types.get(args[1]) in ("bytes", "mutbytes") and not suffix:
        text = f"{args[0]} = {args[1]}.len"
    elif ((op, len(args)) in {("bytes.load", 3), ("bytes.read", 4)}
          and suffix == " ?" and types.get(args[1]) in ("bytes", "mutbytes")
          and all(SCALAR.fullmatch(arg) for arg in args)):
        layout = "." + args[3] if op == "bytes.read" else ""
        text = f"{args[0]} = {args[1]}{layout}[{args[2]}]"
    elif ((op, len(args)) in {("bytes.store", 3), ("bytes.write", 4)}
          and suffix == " ?" and types.get(args[0]) == "mutbytes"
          and all(SCALAR.fullmatch(arg) for arg in args)):
        layout = "." + args[2] if op == "bytes.write" else ""
        text = f"{args[0]}{layout}[{args[1]}] = {args[-1]}"
    else:
        text = op + "(" + arguments(args) + ")" + suffix
    return label + [text]


def comment(line):
    # A number sign inside a string is an input byte.
    match = re.match(r'^(?:[^"#]|"(?:[^"\\]|\\.)*")*(#.*)?$', line)
    return match.group(1) or ""


def lift(source, declarations):
    lines = source.splitlines()
    for decl in reversed(declarations):
        start = decl["line"] - 1
        if not re.match(r"^(?:(?:private|policy) )?proc ", lines[start].strip()):
            continue
        stop = next(i for i in range(start + 1, len(lines)) if lines[i].split("#", 1)[0].strip() == "end")
        body = dict(decl["body"])
        header, types = signature(decl["head"], decl["body"])
        converted = [header + ("  " + comment(lines[start]) if comment(lines[start]) else "")]
        for i in range(start + 1, stop):
            note = comment(lines[i])
            if i + 1 not in body:
                if lines[i].strip() and not note:
                    raise ValueError(f"line {i+1}: expected a physical source instruction")
                converted.append("  " + note if note else "")
                continue
            stmts = statement(body[i+1], types)
            converted.extend("  " + stmt for stmt in stmts)
            if note:
                converted[-1] += "  " + note
        lines[start:stop + 1] = converted
    return "\n".join(lines) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path, nargs="+")
    p.add_argument("--lake", default="lake")
    p.add_argument("--out", type=Path, help="write verified files under this directory")
    p.add_argument("--revision", help="read repository-relative modules and their imports from Git")
    args = p.parse_args()
    if len(args.sources) > 1 and args.out is None:
        p.error("supply --out for multiple modules")
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp).resolve()
        paths = (restore_modules(args.revision, args.sources, scratch / "source") if args.revision
                 else [path.resolve() for path in args.sources])
        base = Path(os.path.commonpath([path.parent for path in paths]))
        originals = read_modules(paths, args.lake)
        targets = []
        for path, declarations in zip(paths, originals, strict=True):
            target = scratch / "surface" / path.relative_to(base)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(lift(path.read_text(), declarations))
            targets.append(target)
        subprocess.run([args.lake, "env", "lean", "--run", HERE / "SourceWords.lean",
                        "check", *paths, *targets], cwd=CORE, check=True, stdout=sys.stderr)
        for path, target in zip(paths, targets):
            if args.out is None:
                sys.stdout.write(target.read_text())
            else:
                dest = args.out / path.relative_to(base)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(target.read_text())


if __name__ == "__main__":
    main()
