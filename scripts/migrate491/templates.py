"""Preserve draft template visibility and fragment selection."""


def rewrite(src):
    for line in src.trace("template_headers"):
        pos = src.offset(line)
        src.replace(pos, pos, "pub ")
    choices = {}
    for line, col, expand in src.trace("templates"):
        choices.setdefault(src.offset(line, col), set()).add(expand)
    for pos, uses in choices.items():
        if len(uses) > 1:
            src.review(pos, "This row calls a procedure in one expansion and a fragment in another")
        elif True in uses:
            src.replace(pos, pos, "expand ")
