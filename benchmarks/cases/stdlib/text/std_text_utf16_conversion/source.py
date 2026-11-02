"""Time the original UTF-16 conversion while reusing its frozen library and buyer."""
import os
from pathlib import Path
import shutil


def write_source(root, work):
    primitive = root / "benchmarks/cases/stdlib/primitives/std_primitive_utf16"
    shared = root / "benchmarks/cases/stdlib/text/shared"
    for library in (shared / "source").glob("*.vive"):
        shutil.copyfile(library, work / library.name)
    for name in ("cost.vive", "utf16.vive", "utf16_unit.vive"):
        shutil.copyfile(primitive / name, work / name)
    # The UTF-16 decoder uses the original scalar encoder and reserve policy.
    # The borrow iterator methods share the private Utf8Str and Utf8Chars records.
    view = work / "utf8_view.vive"
    view.write_text("import utf16_unit.vive\n" + view.read_text() + "\n"
                    + Path(__file__).with_name("chars-next.vive").read_text() + "\n"
                    + (primitive / "encode.vive").read_text())
    source = work / "cost.vive"
    clock = shared / "clock.vive"
    program = source.read_text().replace("  buffer.init buf n else denied", """  le 0xfffffffffffffffe mode -> clock prepared
clock:
  call text_elapsed mode result ?
  return ok
prepared:
  buffer.init buf n else denied""")
    program = program.replace("call measured_decode data mode text", "call timed_decode data mode text")
    program = program.replace("call measured_encode root result", "call timed_encode root result")
    wrappers = Path(__file__).with_name("regions.vive").read_text()
    source.write_text("import " + os.path.relpath(clock, work) + "\n" + program + "\n" + wrappers)
    return source
