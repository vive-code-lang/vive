"""Use the same owned input tables and output frame for both clone interfaces."""
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent


def render(output, *, borrowed, word=False, clocks=""):
    source = (HERE / "owners.vive").read_text()
    if borrowed:
        first = source.index("private proc assign_range")
        last = source.index("private proc release_table")
        provider = (HERE / "borrowed_range.vive.in").read_text()
        source = source[:first] + provider + "\n" + source[last:]
        source = source.replace("import ../../std/slice_clone.vive",
                                "import ../../std/slice_clone.vive\nimport ../../std/slice_clone_by.vive")
    for module in ["slice_clone", "slice_clone_by"]:
        name = f"../../std/{module}.vive"
        source = source.replace("import " + name, "import " + os.path.relpath(HERE / name, output))
    item = "word_item.vive" if word else os.path.relpath(HERE.parent / "slice-fill/item.vive", output)
    source = source.replace("import ../slice-fill/item.vive", "import " + item + "\n" + clocks)
    if word:
        source = source.replace("FillItem", "word")
    return "import storage\n" + source
