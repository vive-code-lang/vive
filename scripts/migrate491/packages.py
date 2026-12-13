"""Move draft package units and standard imports to a single source library."""
import json
from pathlib import Path
import re
import tomllib


def _files(value):
    if isinstance(value, str):
        return [n if Path(n).suffix else n + ".vive" for n in value.split()]
    return value


def _field(section, key, value):
    """Find the original key and string or array, including multiline values."""
    match = re.search(rf"(?m)^[ \t]*({key})[ \t]*=[ \t]*", section)
    if not match:
        raise ValueError(f"cannot locate {key} in this TOML table")
    start = match.end()
    delimiter = "]" if isinstance(value, list) else section[start]
    if isinstance(value, str) and section.startswith(delimiter * 3, start):
        delimiter *= 3
    first = start + len(delimiter)
    for end in re.finditer(re.escape(delimiter), section[first:]):
        stop = first + end.end()
        try:
            parsed = tomllib.loads("value = " + section[start:stop])
        except tomllib.TOMLDecodeError:
            continue
        if parsed.get("value") == value:
            return match.span(1), (start, stop)
    raise ValueError(f"cannot locate the complete {key} value")


def _combine(section, table, keys):
    names = [k for k in keys if k in table]
    if not names or names == ["sources"]:
        return
    fields = [_field(section, n, table[n]) for n in names]
    values = [table.pop(n) for n in names]
    key, value = fields[0]
    if names[0] != "sources":
        yield (*key, "sources")
    table["sources"] = values[0]
    if len(values) > 1:
        files = list(dict.fromkeys(f for v in values for f in _files(v)))
        if files != _files(values[0]):
            table["sources"] = files
            yield (*value, json.dumps(files, ensure_ascii=False))
        for (start, _), (_, stop) in fields[1:]:
            yield start, stop, ""


def _standard(section, std, inline, additions):
    before = std["modules"]
    names = before.split() if isinstance(before, str) else before
    moved = {"std.hashmap": "map", "std.hashset": "set"}
    after = list(dict.fromkeys(moved.get(n, n.removeprefix("std.").replace("/", ".")) for n in names))
    after.extend(n for n in additions if n not in after)
    if after == names:
        return
    std["modules"] = " ".join(after) if isinstance(before, str) else after
    at = 0
    if inline:
        match = re.search(r"(?m)^[ \t]*std[ \t]*=[ \t]*\{.*?\b(modules)[ \t]*=", section)
        if not match:
            raise ValueError("cannot locate std.modules in the dependencies table")
        at = match.start(1)
    _, (start, stop) = _field(section[at:], "modules", before)
    yield at + start, at + stop, json.dumps(std["modules"], ensure_ascii=False)


def manifest(src, additions=()):
    """Rewrite only affected fields. Other manifest edits can use the same spans."""
    data = tomllib.loads(src.text)
    units = iter(data.get("module", []))
    std = data.get("dependencies", {}).get("std")
    headers = list(re.finditer(r"(?m)^[ \t]*(\[\[?[\w.]+\]\]?)[ \t]*(?:#.*)?\r?$", src.text))
    for i, h in enumerate(headers):
        name, base = h[1], h.end()
        section = src.text[base:headers[i + 1].start() if i + 1 < len(headers) else None]
        if name == "[package]":
            if "language" not in data["package"]:
                newline = "\r\n" if src.text[base - 1] == "\r" else "\n"
                src.replace(base + 1, base + 1, 'language = "1"' + newline)
                data["package"]["language"] = "1"
            changes = _combine(section, data["package"], ["sources", "templates"])
        elif name == "[[module]]":
            table = next(units, None)
            if table is None:
                src.review(base, "cannot identify this module table")
                return
            changes = _combine(section, table, ["core", "surface"])
        elif isinstance(std, dict) and "modules" in std and (
                name == "[dependencies.std]" or name == "[dependencies]" and re.search(r"(?m)^\s*std\s*=", section)):
            changes = _standard(section, std, name == "[dependencies]", additions)
        else:
            continue
        try:
            for start, stop, replacement in changes:
                src.replace(base + start, base + stop, replacement)
        except ValueError as e:
            src.review(base, str(e))
            return
    if additions and std is None:
        nl = "\r\n" if "\r\n" in src.text else "\n"
        lines = ["", "[dependencies.std]", "modules = " + json.dumps(additions), ""]
        src.replace(len(src.text), len(src.text), nl.join(lines))
    if "language" not in data.get("package", {}):
        src.review(0, 'declare language = "1" in a [package] table')
    if "templates" in data.get("package", {}) or any(
            "core" in m or "surface" in m for m in data.get("module", [])):
        src.review(0, "use a [package] or [[module]] table for the draft source list")
    if isinstance(std, dict):
        names = std.get("modules", [])
        names = names.split() if isinstance(names, str) else names
        if any(n.startswith("std.") or "/" in n for n in names):
            src.review(0, "write std.modules in the [dependencies] table")
