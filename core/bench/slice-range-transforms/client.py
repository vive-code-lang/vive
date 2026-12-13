"""Instantiate the same checked range entry for correctness and instruction profiles."""
from pathlib import Path

here = Path(__file__).resolve().parent


def make(d,kind):
    s=(here/"trace.vive.in").read_text()
    words=kind=="word"
    replacements=dict(T=kind,
        MAKE="set item head" if words else "xor tail head 90\n  owner.from item head tail else refused",
        READ="set head value" if words else "owner.load head value 0 else malformed",
        SAME_OR_COPY=("eq mode 1 -> sibling copy\nsibling:\n  " if words else "")+
            f"call vector_swap_disjoint_slices<{kind}> left a b c d -> accepted rejected"+
            ("\ncopy:\n  call vector_copy_within left a b c -> accepted rejected" if words else ""))
    for k,v in replacements.items():s=s.replace("@"+k+"@",v)
    if not words:s=s.replace("done:\n  drop vec","malformed:\n  drop value\n  drop vec\n  return err\ndone:\n  drop vec")
    p=d/"trace.vive";p.write_text(s);return p


def copy_case(kind, measured=""):
    fixture = (here.parent / "slice-join/bulk/case.vive.in").read_text()
    case = (here / "copy_from.vive.in").read_text()
    source = "\n".join(("import std.slice_range_transfer (vector_copy_from)", fixture, measured, case))
    convert = {"word": "set item bits", "f32": "fp.from_bits item bits else discard", "f64": "fp.from_bits item bits"}
    return (source.replace("@T@", kind).replace("@COPY@", "measured" if measured else "vector_copy_from")
            .replace("@FROM_BITS@", convert[kind])
            .replace("@TO_BITS@", "set bits item" if kind == "word" else "fp.bits bits item"))
