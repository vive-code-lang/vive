"""Instantiate the same checked range entry for correctness and instruction profiles."""
from pathlib import Path
import os

here = Path(__file__).resolve().parent
core = here.parents[1]


def make(d,kind):
    s=(here/"trace.vive.in").read_text()
    words=kind=="word"
    replacements=dict(LIB=os.path.relpath(core/"std/slice_range_transfer.vive",d),T=kind,
        MAKE="set item head" if words else "xor tail head 90\n  owner.from item head tail else refused",
        READ="set head value" if words else "owner.load head value 0 else malformed",
        SAME_OR_COPY=("eq mode 1 -> sibling copy\nsibling:\n  " if words else "")+
            f"call vector_swap_disjoint_slices<{kind}> left a b c d -> accepted rejected"+
            ("\ncopy:\n  call vector_copy_within_words left a b c -> accepted rejected" if words else ""))
    for k,v in replacements.items():s=s.replace("@"+k+"@",v)
    if not words:s=s.replace("done:\n  drop vec","malformed:\n  drop value\n  drop vec\n  return err\ndone:\n  drop vec")
    p=d/"trace.vive";p.write_text(s);return p
