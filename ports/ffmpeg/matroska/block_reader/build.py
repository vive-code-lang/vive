"""Build the checked Matroska Block/SimpleBlock reader."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_block_read",)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_block_reader.h", link / "mkv_block_reader.h")
    clock, block = HERE / "timing.vive", HERE / "block.vive"
    ambient = HERE.parents[3] / "core/std/ambient_f64.vive"
    machine = ambient.parent / "native/float_to_int.vive"
    groups = ((clock, ("mkv_block_lace_duration",), ()), (block, ROOTS, (block, ambient, machine)))
    return archive_exports(link, native, runtime, cc, "mkv_block_reader.h", "libvive_mkv_block_reader.a",
                           groups, ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           asm_modules={block: (machine,)})
