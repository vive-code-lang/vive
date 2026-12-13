"""Use the same owned input tables and output frame for both clone interfaces."""
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent


def render(output, *, borrowed, word=False, clocks=""):
    source = (HERE / "owners.vive").read_text()
    if borrowed:
        first = source.index("proc assign_range")
        last = source.index("proc release_table")
        provider = (HERE / "borrowed_range.vive.in").read_text()
        source = source[:first] + provider + "\n" + source[last:]
        source = "import std.slice_clone_by (clone_resident_from, slice_clone_from_by)\n" + source
    item = "word_item.vive" if word else os.path.relpath(HERE.parent / "slice-fill/item.vive", output)
    source = source.replace('"../slice-fill/item.vive"', f'"{item}"')
    source += "\n" + clocks + "\n"
    if word:
        source = source.replace("(FillItem, ", "(").replace("FillItem", "word")
    return source
