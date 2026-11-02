"""Bracket only the original checked map/set traversal, with its tree resident."""
from pathlib import Path


def write_source(root: Path, directory: Path) -> Path:
    original = root / "core/bench/btree-retain/cost.vive"
    body = original.read_text().replace("import ../../std/btree_set.vive",
                                        "import repo/core/std/btree_set.vive")
    body = body.replace("import cases.vive", "import repo/core/bench/btree-retain/cases.vive")
    for worker in ("map_walk", "set_walk"):
        call = "  call " + worker + " tree mask visits digest else bad_digest"
        body = body.replace(call, "  call queue_mark 1 else bad_digest\n" + call +
                            "\n  call queue_mark 0 else bad_digest")
    dispatcher = """
proc retain_region in n:word mask:word kind:word result?:word ok = result err =
  locals shape:word
  set shape 0
  eq kind 0 -> map set
map:
  call measure_map n mask shape result ?
  return ok
set:
  call measure_set n mask shape result ?
  return ok
end
"""
    source = directory / "retain.vive"
    source.write_text("import repo/benchmarks/cases/stdlib/queues/std_queue_common/region.vive\n" +
                      body + dispatcher)
    return source
