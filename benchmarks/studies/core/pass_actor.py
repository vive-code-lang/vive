"""Build a small native Lean observer against a prepared Core compiler."""
import json
import subprocess

from benchmarks.toolchain_sources import issuer_lock


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.is_file() or path.read_text() != content:
        path.write_text(content)


def build(folder, core, *, package, module, program, source, lake, dependencies=None):
    binary = folder / '.lake/build/bin' / program
    with issuer_lock(folder):
        for name, content in (dependencies or {}).items():
            write(folder / (name+'.lean'), content)
        write(folder / (module+'.lean'), source)
        write(folder / 'lean-toolchain', (core/'lean-toolchain').read_text())
        config = ['name = '+json.dumps(package), 'version = "0.1.0"', '[[require]]', 'name = "vive"',
                  'path = '+json.dumps(str(core.resolve()))]
        for name in dependencies or {}:
            config.extend(['[[lean_lib]]', 'name = '+json.dumps(name)])
        config.extend(['[[lean_exe]]',
                  'name = '+json.dumps(program), 'root = '+json.dumps(module)])
        write(folder/'lakefile.toml', '\n'.join(config)+'\n')
        subprocess.run([lake,'build',program],cwd=folder,check=True)
    return binary
