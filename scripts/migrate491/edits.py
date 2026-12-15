"""Compose local source changes in the draft compiler's character coordinates."""
from bisect import bisect_right
from copy import copy
from dataclasses import dataclass, field
from io import StringIO
from pathlib import Path
from typing import Callable


Render = Callable[[int, int], str]


def split_tokens(tokens, marks, separators=()):
    depth, start = 0, 0
    for i, t in enumerate(tokens):
        if depth == 0 and t.start in separators:
            yield tokens[start:i], ","
            start = i
        elif depth == 0 and t.text in marks:
            yield tokens[start:i], t.text
            start = i + 1
        depth += (t.text in ("(", "[")) - (t.text in (")", "]"))
    yield tokens[start:], ""


def source_lines(text):
    """Keep LF endings. Unicode separators can occur inside a literal or comment."""
    return StringIO(text).readlines()


def indent(text, prefix):
    return "".join(prefix + row if row.strip() else row for row in source_lines(text))


def all_spellings(sources):
    return set().union(*(src.spellings for src in sources))


def fresh(names, name):
    # An unnamed provider result has an internal Core slot name.
    if not name.isidentifier():
        name = "result"
    trial = name
    i = 0
    while trial in names:
        i += 1
        trial = f"{name}_{i}"
    names.add(trial)
    return trial


def comments(src, tokens):
    # Comments fall outside the authored token spans.
    return "".join(gap + "\n" for a, b in zip(tokens, tokens[1:])
                   if (gap := src.text[a.end:b.start].strip()))


@dataclass(eq=False)
class Edit:
    start: int
    end: int
    replacement: str | Callable[[Render], str]
    order: int = 0
    children: list["Edit"] = field(default_factory=list)


class Source:
    def __init__(self, path: Path, text: str, traces=None):
        self.path = path.resolve()
        self.text = text
        self.adapter = False
        self._lines = [0, *(i + 1 for i, c in enumerate(text) if c == "\n")]
        self._traces = traces or {}
        self._edits = {}
        self.issues = []

    def offset(self, line: int, column: int = 1) -> int:
        return self._lines[line - 1] + column - 1

    def position(self, offset: int) -> tuple[int, int]:
        line = bisect_right(self._lines, offset)
        return line, offset - self._lines[line - 1] + 1

    def trace(self, name: str) -> list:
        return self._traces.get(name, [])

    def review(self, offset: int, explanation: str):
        line, column = self.position(offset)
        self.issues.append(f"{self.path}:{line}:{column}: {explanation}")

    def replace(self, start: int, end: int, replacement: str | Callable[[Render], str],
                order: int = 0):
        """Replace a half-open range. An enclosing edit can render parts of its old text."""
        self._edits[start, end, replacement, order] = None

    def variant(self):
        """Share decisions and review issues while editing a second spelling."""
        variant = copy(self)
        variant._edits = self._edits.copy()
        return variant

    def apply(self, span: tuple[int, int] | None = None) -> str:
        """Render the file, or copy a selected operand with its nested edits."""
        # Insertion at a shared boundary belongs between the adjacent replacements.
        start, stop = span or (0, len(self.text))
        root = Edit(start, stop, lambda render: render(start, stop))
        stack = [root]
        edits = (Edit(a, b, replacement, order) for a, b, replacement, order in self._edits
                 if not span or start <= a < stop and start < b <= stop)
        for edit in sorted(edits, key=lambda e: (e.start, e.end != e.start, -e.end,
                                                 e.order, isinstance(e.replacement, str))):
            while len(stack) > 1 and edit.start >= stack[-1].end:
                stack.pop()
            if edit.end > stack[-1].end:
                self.review(edit.start, "overlapping changes require a manual rewrite")
                continue
            stack[-1].children.append(edit)
            if edit.end > edit.start:
                stack.append(edit)

        def emit(edit):
            used = set()

            def render(start, end):
                pieces = []
                for child in edit.children:
                    if child.start < start or child.end > end:
                        continue
                    if child.start == end and edit is not root:
                        continue
                    pieces.extend((self.text[start:child.start], emit(child)))
                    start = child.end
                    used.add(child)
                pieces.append(self.text[start:end])
                return "".join(pieces)

            value = edit.replacement
            result = value if isinstance(value, str) else value(render)
            for child in edit.children:
                if child not in used:
                    self.review(child.start, "an enclosing change would discard this rewrite")
            return result

        return emit(root)
