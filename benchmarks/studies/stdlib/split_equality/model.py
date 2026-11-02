"""The five held-key traversal experiments and their independently computed digest."""
from functools import cache
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MASK = (1 << 64) - 1
HISTORICAL = "cea48e724c203c2e491000de69fe9cd63ecdcc62"
BASE = "01f515bd7256523e3a7fa553367d3df6eb113e30"
PREFIX = "eebada3541d45fa6d6353baa7e7e0364f5f552c3"
DIRECT = "1bf6d529271c8ec2dc836d75a89061f1474a855d"
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
# Each private treatment restores its original authored input on the public query graph.
TREATMENTS = {
    "cursor": (BASE, "workload.vive", None),
    "resident-direct": (BASE, "direct.vive", "68c1de0c554d8cb72b78bb1359713610bd25c404"),
    "resident-hoisted": (BASE, "hoisted.vive", "126807d9a58ff77cc6e953b9bbfc2026ee498321"),
    "resident-reborrow": (BASE, "reborrow.vive", "9766320105d228587f714b30600b2b0bc9df65dd"),
    "public-direct": (DIRECT, "equal.vive", None),
    "public-probed": (BASE, "equal.vive", "44ebfbfd3849077662b9557d940d4d9b3f87d26e"),
    "pure-cursor": (BASE, "pure-cursor.vive", "f5fb27b243e82f99c812d61588d37d2305a6028d"),
    "bounded": ("b095ee9bbe143cb1cac279f31b1652f857ea9286", "equal.vive", None),
    "prefix": (PREFIX, "equal.vive", None),
    **{role: (pin, "equal.vive", None) for role,pin in FROZEN.items()},
}
EDITION_IDS = {edition: f"stdlib-split-equality-{edition}-clock" for edition in ("resident", "public", "held", "clang", "prefix")}


@cache
def digest(n, pattern):
    if pattern == "unique":
        return (7 * 33 * 33 if not n else (7 * 33 * 33 + n - 1) * 33 + n) & MASK
    value, start = 7, 0
    for position in range(0, n, 4):
        value = (33 * value + position - start) & MASK
        start = position + 1
    return (33 * ((33 * value + n - start) & MASK) + n) & MASK


@cache
def histories():
    return json.loads(gzip.decompress((HERE / "original-observations.json.gz").read_bytes()))


def cases(edition):
    if edition != "frozen":
        history = histories()[edition]
        return history["families"], [tuple(history["cases"][i]) for i in history["schedule"]], history["seed"]
    families = {}
    for kind in ("word", "owner"):
        for pattern in ("unique", "repeated"):
            for other in ("before", "rust-pure", "clang"):
                tag = f"{kind}-{pattern}-{other}"
                families[tag] = dict(kind=kind, pattern=pattern, left="after", right=other)
    return families, [(tag,n,2,layout) for tag in families for n in (4096,65536)
                      for layout in ("clock-first","kernel-first")], 809952
