"""Link a clock driver and its measured body in the two historical placements."""
from collections.abc import Mapping, Sequence
from pathlib import Path
import subprocess


def link_layouts(directory: Path, driver_source: Path,
                 providers: Mapping[str, tuple[str, Path, Sequence[str]]], cc: str) -> None:
    driver = directory / "clock.o"
    spacing = directory / "spacing.o"
    subprocess.run([cc, "-O3", "-march=x86-64-v3", "-std=c11", "-c", driver_source, "-o", driver], check=True)
    assembly = directory / "spacing.S"
    assembly.write_text(".text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
    subprocess.run([cc, "-c", assembly, "-o", spacing], check=True)
    for role, (linker, body, libs) in providers.items():
        out = directory / role
        out.mkdir()
        for layout, objects in (("clock-first", [driver, body]), ("clock-padded", [driver, spacing, body])):
            subprocess.run([linker, *objects, *libs, "-o", out / layout], check=True)
