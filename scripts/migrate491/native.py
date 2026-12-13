"""Keep the checked callable name, frame and host target in native declarations."""
from itertools import groupby


def rewrite(src):
    # Draft 491 allowed a mode word to name a provider. Its parser records
    # the name's authored position and whether the expanded frame has vacancies.
    selected = {}
    for position, payload in src.trace("signatures"):
        selected.setdefault(position, set()).add("proc " if payload[-1] else "fn ")
    for _, tokens in groupby(src.tokens, key=lambda t: t.line):
        row = list(tokens)
        first = row[0]
        i = int(first.text in ("private", "pub"))
        if len(row) < i + 2:
            continue
        kind, mode = row[i].text, row[i + 1].text
        if kind == "extern" and mode in ("c", "region"):
            name = next((t for t in row[i + 2:] if t.start in selected), None)
            if name is None or len(selected[name.start]) != 1:
                src.review(first.start, "no unique draft signature for this provider")
            else:
                src.replace(name.start, name.start, next(iter(selected[name.start])))
        elif kind == "asm" and first.text == "private":
            src.replace(first.start, row[i].start, "")
        elif kind == "ambient" and first.text == "private":
            src.replace(first.start, row[i].end, "ambient fn")
            # An interpolated name can span several adjacent tokens.
            op = next(t for t in row[i + 2:] if src.text[t.start - 1].isspace())
            src.replace(op.start, op.start, "= ")
        elif kind == "foreign" and mode == "trusted":
            proc = next(j for j, t in enumerate(row) if t.text == "proc")
            target = next(t for t in row[proc + 2:] if t.text in ("c", "region", "vtable")
                          and src.text[t.start - 1].isspace() and src.text[t.end].isspace())
            modes = [t.text for t in row[i + 2:proc] if t.text != "nounwind"]
            prefix = [] if first.text == "private" else ["pub"]
            prefix += ["extern", target.text] + ([] if target.text == "region" else modes)
            src.replace(first.start, row[proc].start, " ".join(prefix) + " ")
            src.replace(target.start, target.end, "=")
