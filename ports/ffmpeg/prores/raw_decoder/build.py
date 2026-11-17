"""Build the checked frame, tile, and coefficient operations for ProRes RAW."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("prores_raw_decode_frame", "prores_raw_decode_tile")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("raw_decoder_vive.h", "raw_frame_api.h", "raw_tile_api.h", "ff_frame.h", "ff_tile.h"):
        copyfile(HERE / header, out / header)
    # Keep FFmpeg's internal table symbols available from the same checked
    # definitions the CPU entropy decoder uses.
    kind = {"dc": "dc", "ac": "ac", "run": "rn", "line": "ln"}
    with (out / "prores_raw_books.h").open("w") as output:
        for name, width, values in checked_tables(compiler, HERE / "books.vive"):
            family = name.removeprefix("prores_raw_").removesuffix("_book")
            ctype = "uint8_t" if width == 8 else "int16_t"
            print(f"const {ctype} ff_prores_raw_{kind[family]}_cb[] = {{"
                  + ", ".join(map(str, values)) + "};", file=output)
    frame, tile = HERE / "frame.vive", HERE / "tile.vive"
    return archive_exports(out, compiler, runtime, cc, "raw_decoder_vive.h",
                           "libvive_prores_raw_decoder.a",
                           ((frame, (ROOTS[0],), (frame,)), (tile, (ROOTS[1],), (tile,)),
                            (HERE / "entropy.vive", ("prores_raw_coefficients",), ())))
