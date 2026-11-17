"""Build a checked FFplay archive and its private provider ABI."""
import shutil

from avutil.local_exports import archive_exports


def player_archive(directory, link, compiler, cc, runtime, name, groups, *, procedures=None, flags=()):
    link.mkdir(parents=True, exist_ok=True)
    for header in directory.glob("*.h"):
        shutil.copyfile(header, link / header.name)
    archive = archive_exports(link, compiler, runtime, cc, f"vive_ffplay_{name}.h",
                              f"libvive_ffplay_{name}.a", groups, flags, procedures=procedures)
    # Let the C compiler check the private ffplay adapters against the same
    # foreign declarations that the separately compiled Surface code calls.
    prototypes = {}
    for _, roots, _ in groups:
        for root in roots:
            with (link / (root + ".c")).open() as unit:
                for line in unit:
                    if line.startswith("extern bool "):
                        prototypes[line] = None
    (link / f"ffplay_{name}_abi.h").write_text("".join(prototypes))
    return archive
