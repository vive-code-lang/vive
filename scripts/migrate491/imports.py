"""Keep the draft caller's file selections, including transitive providers."""
from collections import defaultdict
from itertools import groupby
import json
import os
from pathlib import Path
import re


def _visible(root, exports, edges):
    names = defaultdict(set)
    pending, seen = [root], set()
    while pending:
        file = pending.pop()
        if file in seen:
            continue
        seen.add(file)
        for name in exports.get(file, ()):
            names[name].add(file)
        pending.extend(edges.get(file, ()))
    return names


def _provider(src, row):
    path = Path(row["path"])
    for layer in ("core", "surface"):
        library = src.draft / layer / "std"
        if path.is_relative_to(library):
            key = path.relative_to(library).with_suffix("")
            return "std." + ".".join(key.parts), key.name
    name = row.get("name", "")
    if row.get("alias") and not name.endswith(".vive") and "/" not in name and not name.startswith("std."):
        return name, name.rsplit(".", 1)[-1]
    label = os.path.relpath(path, src.path.parent)
    return json.dumps(label, ensure_ascii=False), path.stem


def _selections(src, lines):
    """List only suffixes for which the draft chose this prefix."""
    for tokens in lines.values():
        kind = tokens[0].text
        if kind not in ("types", "calls") or tokens[-1].text != "*":
            continue
        stem = "".join(t.text for t in tokens[1:-2])
        lead = stem + ("_" if kind == "calls" else "")
        names = sorted(n for k, n, target in src.bindings["selected"] if kind == k and target == lead + n)
        if names:
            src.replace(tokens[-1].start, tokens[-1].end, " ".join(names))
        else:
            src.replace(tokens[0].start, tokens[-1].end, "")


def rewrite(src):
    lines = {line: list(ts) for line, ts in groupby(src.tokens, key=lambda t: t.line)}
    _selections(src, lines)
    for tokens in lines.values():
        if len(tokens) == 2 and tokens[0].text == "import" and tokens[1].text in ("channel", "publication", "transaction"):
            src.replace(tokens[1].start, tokens[1].end, "std." + tokens[1].text)
    if not src.imports:
        return
    info = src.bindings
    exports = dict(info["exports"])
    edges = dict(info["reexports"])
    originals = dict(info["origins"])
    own = set(exports.get(str(src.path), ()))
    needed = set(info["used"]) - own
    available = {row["path"]: _visible(row["path"], exports, edges) for row in src.imports}
    selected = defaultdict(set)
    # A public file edge exposed the public chain even to future callers.
    published = set()
    for row in src.imports:
        if row["kind"] != "publish":
            continue
        path = row["path"]
        for name in available[path].keys() - own - published:
            selected[path].add(name)
            published.add(name)
    extra = {}
    for name in sorted(needed - published):
        origin = originals.get(name)
        if origin == str(src.path):
            continue
        direct = [p for p, members in available.items()
                  if name in members and (not origin or origin in members[name])]
        if direct:
            selected[direct[0]].add(name)
            continue
        candidates = [p for p, names in exports.items() if name in names and (not origin or origin == p)]
        if len(candidates) > 1:
            src.review(0, f"select the defining file of {name}")
        elif candidates:
            path = candidates[0]
            selected[path].add(name)
            extra[path] = {"path": path, "kind": "plain"}
    aliases = {row["alias"]: row["path"] for row in src.imports if row["alias"]}
    written = set()

    def item(row):
        path = row["path"]
        label, default = _provider(src, row)
        alias = row.get("alias") or default
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", alias):
            alias = "lib"
        while aliases.get(alias, path) != path:
            alias += "_"
        aliases[alias] = path
        if alias != default:
            label += " as " + alias
        names = selected[path] if path not in written else set()
        written.add(path)
        if names:
            label += " (" + ", ".join(sorted(names)) + ")"
        return ("pub " if row["kind"] == "publish" and names else "") + "import " + label

    for line, rows in groupby(src.imports, key=lambda row: row["line"]):
        tokens = lines[line]
        rewritten = [item(row) for row in rows]
        if extra:
            rewritten.extend(map(item, extra.values()))
            extra.clear()
        src.replace(tokens[0].start, tokens[-1].end, "\n".join(rewritten))
