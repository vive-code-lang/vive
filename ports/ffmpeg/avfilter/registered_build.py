"""Install checked filter workers for both FFmpeg's build and standalone callers."""
import shutil

from avutil.local_exports import archive_exports


def filter_library(here, out, native, cc, runtime, groups, headers, flags=(), *, asm_modules=None):
    name = here.name
    include = out / ("vive_" + name)
    include.mkdir(parents=True, exist_ok=True)
    for header in headers:
        shutil.copyfile(here / header, include / header)
    archive = archive_exports(out, native, runtime, cc, f"vive_{name}/{name}.h",
                              "libvive_" + name + ".a", groups,
                              ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                              asm_modules=asm_modules)
    for header in runtime.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    for _, names, _ in groups:
        for root in names:
            shutil.copyfile(out / (root + ".c"), include / (root + ".c"))
    return archive
