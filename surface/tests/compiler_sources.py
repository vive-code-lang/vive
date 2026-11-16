"""List the source inputs to the Surface executable and its Python request client."""
from pathlib import Path
import re


def compiler_paths(root):
    root = Path(root)
    core = root / 'core'
    source_io = core / 'runtime/source_io'
    files = {core / 'lean-toolchain', core / 'lakefile.toml', core / 'lake-manifest.json', root / 'surface/vive',
             root / 'surface/tools/native_frontend.py', source_io / 'lakefile.lean',
             source_io / 'regular.c'}
    pending = [core / 'SurfaceMain.lean']
    while pending:
        module = pending.pop()
        if module in files:
            continue
        files.add(module)
        source = module.read_text()
        for imports in re.findall(r'^import ([^\n]+)', source, re.MULTILINE):
            for name in imports.partition('--')[0].split():
                if name.split('.')[0] not in {'Init', 'Lean', 'Std', 'Lake'}:
                    package = source_io if name == 'ViveSourceIO' else core
                    pending.append(package.joinpath(*name.split('.')).with_suffix('.lean'))
        for filename in re.findall(r'\binclude_str\s+"([^"]+)"', source):
            files.add(module.parent / filename)
    return sorted(files)


def compiler_sources(root):
    return [path.relative_to(root).as_posix() for path in compiler_paths(root)]
