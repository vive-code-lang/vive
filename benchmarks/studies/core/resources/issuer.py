"""Issue historical Core inputs with the loader, standard library and runtime of one compiler."""
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess


@dataclass(frozen=True)
class Issuer:
    core: Path

    @property
    def revision(self):
        return subprocess.check_output(['git', '-C', self.core, 'rev-parse', 'HEAD'], text=True).strip()

    def export(self, source, procedure, symbol, directory):
        directory.mkdir(parents=True, exist_ok=True)
        lines = source.read_text().splitlines(keepends=True)
        legacy = 'import storage' in (self.core / 'std/bit_reader_le.vive').read_text().splitlines()
        if legacy != any(line.strip() == 'import storage' for line in lines):
            entry = directory / source.name
            lines = [line for line in lines if line.strip() != 'import storage']
            entry.write_text(('import storage\n' if legacy else '') + ''.join(lines))
            source = entry
        unit = directory / (symbol + '.c')
        env = dict(os.environ, VIVE_STDLIB=str(self.core / 'std'))
        with unit.open('wb') as output:
            subprocess.run([self.core / '.lake/build/bin/nativeC', 'export', source, procedure, symbol],
                           env=env, stdout=output, check=True)
        return unit


def elf(path):
    output = subprocess.check_output(['size', '-A', path], text=True)
    sections = {name: int(size) for line in output.splitlines() if line.startswith('.')
                for name, size, address in [line.split()]}
    return dict(file_bytes=path.stat().st_size, text_bytes=sum(n for k, n in sections.items() if k == '.text' or k.startswith('.text.')),
                rodata_bytes=sum(n for k, n in sections.items() if k == '.rodata' or k.startswith('.rodata.')),
                section_bytes=sections)
