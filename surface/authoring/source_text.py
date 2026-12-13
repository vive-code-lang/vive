"""Lexical exclusions for measurements of authored Vive source."""
import re


TABLE = re.compile(r"^(?:(?:pub|private|policy)\s+)?table\s+(\S+)")


def omit_comments(text):
    lines = []
    block = False
    literal_indent = None
    for line in text.splitlines():
        row = line.lstrip()
        indent = len(line) - len(row)
        if not block and literal_indent is not None and row and not row.startswith("#"):
            if indent > literal_indent:
                lines.append(line)
                continue
            literal_indent = None
        if not block and row.startswith("|") and not row.startswith("||"):
            lines.append(line)
            continue
        quote = None
        parts = []
        comment = block
        i = 0
        while i < len(line):
            c, pair = line[i], line[i:i+2]
            if block:
                if pair == "*/":
                    block = False
                    i += 2
                else:
                    i += 1
            elif quote:
                parts.append(c)
                i += 1
                if c == "\\" and i < len(line):
                    parts.append(line[i])
                    i += 1
                elif c == quote:
                    quote = None
            elif pair == "/*":
                comment = block = True
                parts.append(" ")
                i += 2
            elif c == "#" or pair == "//":
                comment = True
                break
            else:
                if c in ('"', "`"):
                    quote = c
                parts.append(c)
                i += 1
        code = "".join(parts)
        if comment:
            code = code.rstrip()
            if not code:
                continue
        if re.match(r"(?:asm fragment |instructions(?: |$))", code.lstrip()):
            literal_indent = indent
        lines.append(code)
    return "\n".join(lines) + ("\n" if lines else "")


def omit_payloads(text, names):
    removed = 0
    selected = False
    kept = []
    for line in text.splitlines(keepends=True):
        if selected:
            row = line.strip()
            if not row or row.startswith(("#", "//", "columns ")):
                kept.append(line)
                continue
            # Older revisions can put numeric and byte literals at column 1.
            if line[0].isspace() or row[0] in '-0123456789"' or row.startswith(('b"', 'be"')):
                continue
            selected = False
        kept.append(line)
        match = TABLE.match(line)
        if match and (names is None or match[1] in names):
            removed += 1
            selected = True
    return "".join(kept), removed
