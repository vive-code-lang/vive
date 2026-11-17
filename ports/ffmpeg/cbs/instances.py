"""Build the codec and format instances of FFmpeg's CBS from the same Surface source."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


def format_name(name):
    return "lavf_" + name


def archive(link, compiler, runtime, cc, directory, header, adapters, library, groups,
            *, format_roots=None):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "cbs_instance.h", link / "cbs_instance.h")
    for name in (header, *adapters):
        copyfile(directory / name, link / name)
    exports, procedures, flags = [], {}, {}
    for source, names, grants in groups:
        variants = {format_name(name): name for name in names if format_roots is None or name in format_roots}
        procedures.update(variants)
        flags.update((name, ("-DVIVE_CBS_FORMAT_INSTANCE=1",)) for name in variants)
        exports.append((source, (*names, *variants), grants))
    return archive_exports(link, compiler, runtime, cc, header, library, exports,
                           procedures=procedures, root_flags=flags)
