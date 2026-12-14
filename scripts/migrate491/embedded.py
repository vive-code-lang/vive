"""Lift the authored block without specializing a family's names or slots."""
from . import braced, values
from .edits import source_lines
from .providers import Review


def _header(block):
    name, args = block["name"], block["entry"]
    if "cold" in block["flags"]:
        name += " cold"
    if "deadlock_free" in block["flags"]:
        name += " [deadlock_free]"
    # Embedded procedure bodies ignored the enclosing arithmetic directive.
    name += " [checked]"
    if block["value"]:
        return f"fn {name}({', '.join(args[:-1])}) -> {block['destination']}:word"
    exits = " ".join(f"{side}({', '.join(block[side])})" for side in ("ok", "err"))
    return f"proc {name}({', '.join(args)}) {exits}"


def rewrite(src):
    """Return the statement groups that replace line-based initializer scans."""
    report = src.embedded
    if not report:
        return {}
    module = values.Module(report, src.signatures)
    # The embedded checker calls the physical word Word in every procedure.
    module.domains.pop("Word", None)
    module.names = {t.text for t in src.tokens}
    for sig in src.signatures:
        if sig["kind"] == "physical":
            module.modes[sig["name"]] = {p["name"]: p["mode"] for p in sig["parameters"]}

    rows = {}
    for block in report["blocks"]:
        ts = [t for t in src.tokens if block["header"] <= t.line <= block["end"]]
        pad = " " * (ts[0].column - 1)
        # Signature migration supplies the visibility modifier.
        ts = ts[next(i for i, t in enumerate(ts) if t.text == "proc"):]
        rows.update((t.line, []) for t in ts)
        header = _header(block)
        if block["statements"] is None:
            marker = next(i for i, t in enumerate(ts) if t.line == block["marker"])
            for row in braced.statements(ts[marker:]):
                rows[row[0].line].append(row)
            braced.embedded_frame(src, ts, header, marker, pad)
            continue
        dest = None if block["value"] else block["destination"]
        fn = values.Function(module, {"name": {"text": block["name"]}}, dest)
        try:
            fn.statements(1, block["statements"])
        except Review as error:
            src.review(ts[0].start, str(error))
            continue
        notes = ["  " + t.rstrip("\r\n") for t in source_lines(braced.comments(src, ts))]
        src.replace(ts[0].start, ts[-1].end, ("\n" + pad).join([header, *notes, *fn.lines]))
    return rows
