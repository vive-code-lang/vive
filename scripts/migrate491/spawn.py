"""Declare authority for public callers that can reach a draft worker launch."""
from .signatures import headers


def rewrite(src):
    if not src.spawn:
        return
    for h in headers(src):
        if (h.public or h.kind == "method") and f"{src.path}:{h.tokens[0].line}" in src.spawn:
            src.replace(h.end, h.end, " !{spawn}", order=1)
