"""Build the registered FMOD and RedSpark audio inputs."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FORMATS = ("fsb", "redspark")


def roots(name):
    return tuple(name + "_" + action for action in ("probe", "header", "packet"))


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in (HERE.parent / "psx/vive_psx.h", HERE.parent / "game_audio/vive_game_audio.h",
                   HERE / "vive_game_banks.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / (name + ".vive"), roots(name), (HERE / (name + ".vive"),)) for name in FORMATS]
    return archive_exports(out, native, runtime, cc, "vive_game_banks.h", "libvive_game_banks.a", groups)
