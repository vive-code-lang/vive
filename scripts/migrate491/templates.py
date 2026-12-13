"""Preserve draft template visibility, operand evaluation and fragment selection."""


def rewrite(src):
    for line in src.trace("template_headers"):
        pos = src.offset(line)
        src.replace(pos, pos, "pub ")
    for line, first, stop in src.trace("template_inputs"):
        # A draft text operand can execute zero or many times. An :expr
        # annotation already requested one inferred private binding.
        src.replace(src.offset(line, first), src.offset(line, stop),
                    "syntax " if first == stop else "")
    choices = {}
    for line, col, expand in src.trace("templates"):
        choices.setdefault(src.offset(line, col), set()).add(expand)
    for pos, uses in choices.items():
        if len(uses) > 1:
            src.review(pos, "This row calls a procedure in one expansion and a fragment in another")
        elif True in uses:
            src.replace(pos, pos, "expand ")
