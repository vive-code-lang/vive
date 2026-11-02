"""Issue the Words owning interface and compile the native archive used by sort clients."""
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import sys


@dataclass(frozen=True)
class WordsProvider:
    archive: Path
    rust_api: Path
    geometry: list[str]
    units: list[Path]


def issue_words(core: Path, fixture: Path, stdlib: Path, output: Path, cc: str) -> WordsProvider:
    output.mkdir(parents=True, exist_ok=True)
    generated = output / 'native'
    subprocess.run([core / '.lake/build/bin/nativeOwn', fixture / 'host.vive', fixture / 'host.api',
                    '/dev/null', generated], env=dict(os.environ, VIVE_STDLIB=str(stdlib)), check=True,
                   stdout=subprocess.DEVNULL)
    geometry = output / 'geometry'
    subprocess.run([cc, '-O2', '-std=c11', '-I', core / 'runtime', generated / 'geometry.c', '-o', geometry], check=True)
    sizes = subprocess.check_output([geometry], text=True).splitlines()
    if sizes != ['Words 24 8', '@word 8 8', '@loan 8 8']:
        raise ValueError(('Words owning ABI', sizes))
    geometry_text = generated / 'geometry.txt'
    geometry_text.write_text('\n'.join(sizes) + '\n')
    api = output / 'api.rs'
    subprocess.run([sys.executable, '-I', '-S', '-B', core / 'tools/host_owned/render_rust.py', '--thread-neutral-provider',
                    generated / 'manifest.json', geometry_text, api], check=True, stdout=subprocess.DEVNULL)
    units = sorted(generated.glob('*.c'))
    objects = []
    for unit in units:
        if unit.name == 'geometry.c':
            continue
        obj = output / (unit.stem + '.o')
        subprocess.run([cc, '-std=c11', '-O3', '-march=x86-64-v3', '-I', core / 'runtime', '-c', unit, '-o', obj], check=True)
        objects.append(obj)
    archive = output / 'libvive_host_owned.a'
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    return WordsProvider(archive, api, sizes, units)
