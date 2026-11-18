"""Build a checked command component against the pinned fftools translation unit."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.packages import Package


def command_package(component, unit, modules, *, native_options=(), value_roots=(), configured_roots=()):
    directory = Path(__file__).resolve().parent / component
    header = f"vive_ffmpeg_{component}.h"
    entries = tuple(root for names in modules.values() for root in names)

    def library(link, compiler, cc, runtime):
        link.mkdir(parents=True, exist_ok=True)
        for h in directory.glob("*.h"):
            shutil.copyfile(h, link / h.name)
        groups = []
        for module, names in modules.items():
            source = directory / (module + ".vive")
            groups.append((source, names, (source,)))
        return archive_exports(link, compiler, runtime, cc, header,
                               f"libvive_ffmpeg_{component}.a", groups, value_roots=value_roots)

    conditional = {name for _, name in configured_roots}
    entries = tuple(name for name in entries if name not in conditional)
    return Package("ffmpeg-" + component.replace("_", "-"), f"fftools/{component}/ffmpeg.patch",
                   "fftools/" + unit, entries, library, tuple(native_options),
                   configured_roots=configured_roots, program_library=("ffmpeg", "vive_ffmpeg_" + component))
