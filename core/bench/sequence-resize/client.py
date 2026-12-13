"""Instantiate a typed resize client for ownership replay or successful-cost runs."""
from pathlib import Path

here = Path(__file__).resolve().parent


def render(template, kind, payload="owner", *, interrupt=True, repeated_words=False):
    ring = kind == "deque"
    fields = {
        "P": kind, "C": kind.title(), "T": payload, "BACK": "_back" if ring else "",
        "FRONT": ", deque_push_front" if ring else "",
        "RESIZE": "sequence_resize" if ring else "vector_resize",
        "RING": ring, "OWNED": payload == "owner",
        "INTERRUPT": interrupt, "REPEAT": repeated_words,
    }
    source = (here / (template + ".vive.in")).read_text()
    for key, value in fields.items():
        source = source.replace(f"@{key}@", str(value).lower() if isinstance(value, bool) else value)
    return source


def fixture(directory, kind, payload="owner", *, interrupt=True, repeated_words=False):
    path = directory / "trace.vive"
    path.write_text(render("workload", kind, payload, interrupt=interrupt, repeated_words=repeated_words))
    return path
