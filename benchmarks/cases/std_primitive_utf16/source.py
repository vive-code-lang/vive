from pathlib import Path
import os
import shutil


def write_source(root, work):
    case = Path(__file__).parent
    for name in ("cost.vive", "utf16.vive", "utf16_unit.vive"):
        shutil.copyfile(case / name, work / name)
    # The archived encoder unpacks Utf8Str and Utf8Chars, which are private
    # to utf8_view. Restore those methods to that module in the staged source.
    std = root / "core/std"
    view = (std / "utf8_view.vive").read_text().replace(
        "import utf8.vive", "import " + os.path.relpath(std / "utf8.vive", work)
        + "\nimport utf16_unit.vive", 1)
    (work / "utf8_view.vive").write_text(view + "\n" + (case / "encode.vive").read_text())
    return work / "cost.vive"
