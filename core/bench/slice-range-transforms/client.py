"""Build the numeric copy client for correctness and instruction profiles."""
from pathlib import Path

here = Path(__file__).resolve().parent


def copy_case(kind, measured=""):
    fixture = (here.parent / "slice-join/bulk/case.vive.in").read_text()
    case = (here / "copy_from.vive.in").read_text()
    source = "\n".join(("import std.slice_range_transfer (vector_copy_from)", fixture, measured, case))
    convert = {"word": "set item bits", "f32": "fp.from_bits item bits else discard", "f64": "fp.from_bits item bits"}
    return (source.replace("@T@", kind).replace("@COPY@", "measured" if measured else "vector_copy_from")
            .replace("@FROM_BITS@", convert[kind])
            .replace("@TO_BITS@", "set bits item" if kind == "word" else "fp.bits bits item"))
