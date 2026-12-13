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
    ranges = {}
    for line, col, paren, required, keys in src.trace("template_ranges"):
        # A trailing draft default was forwarded too. Preserve that choice
        # with explicit operands, keeping the marker for any required prefix.
        names = ([".."] if required else []) + keys
        spelling = (", " if paren else " ").join(names) if keys else ".."
        ranges.setdefault(src.offset(line, col), set()).add(spelling)
    for pos, spellings in ranges.items():
        if spellings == {".."}:
            continue
        if len(spellings) > 1 or src.text[pos:pos+2] != "..":
            src.review(pos, "Supply each defaulted template argument forwarded at this expansion")
        else:
            src.replace(pos, pos+2, spellings.pop())
    _bindings(src)


def _bindings(src):
    from itertools import groupby
    # A literal code list can contain the three names in "static let n = 3".
    literal = None
    for _, tokens in groupby(src.tokens, key=lambda t: t.line):
        row = list(tokens)
        if literal == "end":
            if len(row) == 1 and row[0].text == "end":
                literal = None
            continue
        if literal is not None and row[0].column > literal:
            continue
        literal = None
        head = [t.text for t in row[:2]]
        if len(head) == 2 and head[0] == "codes" and head[1].isidentifier():
            if row[-1].text == "=" or any(t.text == "columns" for t in row):
                literal = row[0].column
            elif all(t.text != "=" for t in row):
                literal = "end"
        if head == ["static", "let"] and len(row) > 3:
            marker = 5 if row[2].text == "{" else 3
            if marker < len(row) and row[marker].text == "=":
                first, end = row[1].start, row[1].end
                src.replace(first, row[2].start if src.text[end:row[2].start].isspace() else end, "")
                src.replace(row[marker].start, row[marker].end, ":=")
