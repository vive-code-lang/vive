"""Bind a command-selected draft provider at the caller's source site."""
import json
import os


def rewrite(src):
    if not src.libraries:
        return
    imports = {row["path"]: row["alias"] for row in src.imports}
    exports = dict(src.bindings["exports"])
    origins = dict(src.bindings["origins"])
    delegated = {p["callee"] for p in src.provider_plans.values()}
    used = set(src.bindings["used"]) - delegated
    names = {t.text for t in src.tokens}
    lines = []
    for path in src.libraries:
        if path in imports:
            continue
        alias = "provider"
        while alias in names:
            alias += "_"
        names.add(alias)
        imports[path] = alias
        label = json.dumps(os.path.relpath(path, src.path.parent), ensure_ascii=False)
        selected = sorted(n for n in exports.get(path, ()) if n in used and
                          origins.get(n, path) == path)
        suffix = " (" + ", ".join(selected) + ")" if selected else ""
        lines.append(f"import {label} as {alias}{suffix}")
    for p in src.provider_plans.values():
        callee = p["callee"]
        alias = imports.get(origins.get(callee))
        if alias:
            p["qualified"] = alias + "." + callee
    if lines:
        if src.braced:
            end = next(t.end for t in src.tokens if t.text == ";")
            src.replace(end, end, "\n" + "\n".join(lines))
        else:
            start = src.tokens[0].start
            src.replace(start, start, "\n".join(lines) + "\n", order=-10)
