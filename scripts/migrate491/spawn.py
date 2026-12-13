"""Declare authority for public callers that can reach a draft worker launch."""
from .signatures import headers


def rewrite(src):
    if not src.spawn:
        return
    sites = set(src.spawn)
    for h in headers(src):
        if (h.public or h.kind == "method") and f"{src.path}:{h.tokens[0].line}" in sites:
            src.replace(h.end, h.end, " !{spawn}", order=1)
