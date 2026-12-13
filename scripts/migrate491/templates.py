"""Preserve draft template visibility, operand evaluation and fragment selection."""
from itertools import groupby

from .products import indent_rows


def defaults(tokens, index, name):
    """Find the authored default for a text operand in the enclosing template."""
    lines = groupby((tokens[i] for i in range(index, -1, -1)), key=lambda t: t.line)
    _, line = next(lines)
    indent = list(line)[-1].column
    for _, line in lines:
        row = list(line)[::-1]
        if row[0].column >= indent or row[0].text == "]":
            continue
        indent = row[0].column
        words = [t.text for t in row]
        if "fragment" in words[:2] or "family" in words[:2]:
            return [row[j+2] for j in range(len(row)-2) if words[j:j+2] == [name, "="]]
        if indent == 1:
            break
    return ()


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


def _private(src, row, col):
    # Keep explicit keys and comments around the retired wildcard.
    start = next(i for i, t in enumerate(row) if t.column == col)
    i = next(i for i in range(start+1, len(row)) if row[i].text == "..")
    first, last = i, i
    if start+2 == len(row):
        first = start
    elif row[i-1].text == ",":
        first -= 1
    elif i+1 < len(row) and row[i+1].text == ",":
        last += 1
    for t in row[first:last+1]:
        pos = t.start
        while src.text[pos-1] in " \t":
            pos -= 1
        adjacent = last+1 < len(row) and row[last+1].start == t.end and row[last+1].text != ","
        src.replace(pos, t.end, " " if adjacent else "")


def _bindings(src):
    # Literal names can spell directives. Generated catalogs can use bindings.
    literal = None
    marked = None
    private = dict(src.trace("template_private"))
    for line, tokens in groupby(src.tokens, key=lambda t: t.line):
        row = list(tokens)
        if line in private:
            _private(src, row, private[line])
        if marked:
            declaration, body, generated = marked
            body.append(row)
            if len(row) == 1 and row[0].text == "end" and row[0].column == declaration.column:
                indent_rows(src, declaration, body)
                marked = None
                continue
            if not generated:
                continue
        elif literal is not None and row[0].column > literal:
            continue
        elif line in src.code_blocks:
            explicit, generated = src.code_blocks[line]
            literal = None if generated or explicit else row[0].column
            if explicit:
                marked = row[0], [], generated
            elif row[-1].text == "=":
                start = row[-1].start
                while src.text[start-1] in " \t":
                    start -= 1
                src.replace(start, row[-1].end, "")
            continue
        else:
            literal = None
        head = [t.text for t in row[:2]]
        if head == ["static", "let"] and len(row) > 3:
            marker = 5 if row[2].text == "{" else 3
            if marker < len(row) and row[marker].text == "=":
                first, end = row[1].start, row[1].end
                src.replace(first, row[2].start if src.text[end:row[2].start].isspace() else end, "")
                src.replace(row[marker].start, row[marker].end, ":=")
