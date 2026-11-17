"""Build the registered AV1 decoder's frame, packet, display and lifetime paths."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
PREDICTION = ("av1_derive_prediction",)
TILES = ("av1_tiles",)
RECEIVE = ("av1_receive",)
CONTEXT = ("av1_current_frame", "av1_sequence_context", "av1_select_format")
DISPLAY = ("av1_t35", "av1_output_frame", "av1_grain_plane")
LIFETIME = ("av1_open", "av1_close", "av1_flush")
VIDEOTOOLBOX = ("av1_vt_record", "av1_vt_submit")
ROOTS = (*PREDICTION, *TILES, *RECEIVE, *CONTEXT, *DISPLAY, *LIFETIME)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "av1_frame_api.h"
    for part in ("frame", "receive", "context", "output", "lifetime", "vt"):
        name = f"av1_{part}_api.h"
        copyfile(HERE / name, out / name)
    for part in ("frame", "receive", "format", "sequence", "current", "output", "lifetime", "vt"):
        name = f"av1_{part}_host.h"
        copyfile(HERE / name, out / name)
    copyfile(HERE / "av1_picture_formats.h", out / "av1_picture_formats.h")
    copyfile(HERE / "av1_levels_host.h", out / "av1_levels_host.h")
    (_, _, limits), = checked_tables(compiler, HERE / "level_table.vive")
    with (out / "av1_level_rows.h").open("w") as record:
        print("static const AV1LevelDescriptor av1_levels[] = {", file=record)
        for pos in range(0, len(limits), 13):
            row = limits[pos:pos+13]
            idx = row[0]
            fields = [*map(str, row[:7]), *(str(rate / 1000000) for rate in row[7:9]), *map(str, row[9:])]
            print(f'    {{ "{2+idx//4}.{idx%4}", ' + ", ".join(fields) + " },", file=record)
        print("};", file=record)
    motion, prediction = HERE / "motion.vive", HERE / "prediction.vive"
    pure = ("av1_shear_invalid", "av1_guess_level")
    groups = [(prediction, PREDICTION, (prediction, motion)), (motion, pure[:1], ()), (HERE / "levels.vive", pure[1:], (runtime.parent / "std/ambient_f32.vive",))]
    for name, entries in (("tiles", TILES), ("receive", RECEIVE), ("context", CONTEXT),
                          ("output", DISPLAY), ("lifetime", LIFETIME), ("videotoolbox", VIDEOTOOLBOX)):
        module = HERE / (name + ".vive")
        groups.append((module, entries, (module,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_av1_decoder.a", groups, value_roots=pure)
