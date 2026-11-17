"""Build checked video filters that borrow FFmpeg frames and plane descriptors."""
from dataclasses import dataclass
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class VideoFilter:
    directory: str
    feature: str
    caller: str
    registrations: str
    header: str
    adapter: str
    entries: dict[str, tuple[str, ...]]
    foreign: tuple[str, ...] = ()
    row_bounds: str | None = None
    fixes: tuple[str, ...] = ()
    assembly: tuple[str, ...] = ()
    configure_probe: str | None = None

    @property
    def roots(self):
        names = tuple(name for group in self.entries.values() for name in group if name != self.configure_probe)
        return (*names, self.row_bounds) if self.row_bounds else names

    def library(self, out, native, cc, runtime):
        out.mkdir(parents=True, exist_ok=True)
        source = HERE / self.directory
        for name in (self.header, self.adapter):
            shutil.copyfile(source / name, out / name)
        grants = tuple(source / (name + '.vive') for name in self.foreign)
        groups = [(source / (module + '.vive'), names, grants) for module, names in self.entries.items()]
        assembly = tuple(source / (name + '.vive') for name in self.assembly)
        asm_modules = {module: assembly for module, _, _ in groups} if assembly else None
        aliases = {}
        if self.row_bounds:
            for header in ('vive_filter_planes.h', 'vive_filter_view.h'):
                shutil.copyfile(HERE / 'planes' / header, out / header)
            rows = HERE.parents[2] / 'core/std/strided_range.vive'
            groups.append((rows, (self.row_bounds,), ()))
            aliases[self.row_bounds] = 'byte_rows_within'
        return archive_exports(out, native, runtime, cc, self.header,
                               'libvive_' + self.feature.replace('-', '_') + '.a', groups,
                               ('-O2', '-fno-fast-math', '-ffp-contract=off'), procedures=aliases, asm_modules=asm_modules)
