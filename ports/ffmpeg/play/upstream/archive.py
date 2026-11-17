"""Build a checked FFplay archive and its private provider ABI."""
import shutil

from avutil.local_exports import archive_exports


def player_archive(directory, link, compiler, cc, runtime, name, groups, *, procedures=None, flags=(), host_prefix="", asm_modules=None):
    link.mkdir(parents=True, exist_ok=True)
    for header in directory.glob("*.h"):
        shutil.copyfile(header, link / header.name)
    archive = archive_exports(link, compiler, runtime, cc, f"vive_ffplay_{name}.h",
                              f"libvive_ffplay_{name}.a", groups, flags, procedures=procedures, asm_modules=asm_modules)
    # Let the C compiler check the private ffplay adapters against the same
    # foreign declarations that the separately compiled Surface code calls.
    declaration = "extern bool " + host_prefix
    prototypes = {}
    for _, roots, _ in groups:
        for root in roots:
            with (link / (root + ".c")).open() as unit:
                for line in unit:
                    if line.startswith(declaration):
                        prototypes[line] = None
    guard = f"VIVE_FFPLAY_{name.upper()}_ABI_H"
    (link / f"ffplay_{name}_abi.h").write_text(
        f"#ifndef {guard}\n#define {guard}\n" + "".join(prototypes) + "#endif\n")
    return archive
