"""Build pinned Core emitters and report independent ELF object measurements."""
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[4]
COMPILER_PATHS = ['core/Vive', 'core/Vive.lean', 'core/NativeMain.lean', 'core/lean-toolchain',
                  'core/lakefile.toml', 'core/lake-manifest.json', 'core/runtime', 'core/std']


def git_files(repo, revision, files, dest):
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=dest.parent) as temp:
        subprocess.run(['git', '-C', repo, 'archive', '--output', temp.name, revision, *files], check=True)
        with tarfile.open(temp.name) as archive:
            archive.extractall(dest, filter='data')


def issuer_source(role, revision, cache, repo=ROOT):
    if role in ('word', 'map'):
        sys.path.insert(0, str(ROOT))
        from benchmarks.studies.ffmpeg.prepare import stage_snapshot
        inputs = Path(__file__).resolve().parent / 'inputs'
        inventory = json.loads((inputs / 'issuers.json').read_text())
        issuer = inventory['issuers'][role]
        snapshot = {'revision': revision, 'files': inventory['shared_files'] + issuer['files']}
        source = stage_snapshot(repo, cache, 'fifo-' + role + '-issuer', inventory['public_base'],
                                snapshot, inputs / (role + '-issuer.patch'), with_ffmpeg=False)
    else:
        source = cache / revision
        if not (source / 'core/lakefile.toml').is_file():
            git_files(repo, revision, COMPILER_PATHS, source)
    return source / 'core'


def compiler(role, revisions, overrides, cache, lake):
    core = overrides[role] if role in overrides else issuer_source(role, revisions[role], cache)
    native = core / '.lake/build/bin/nativeC'
    if not native.is_file():
        subprocess.run([lake, 'build', 'nativeC'], cwd=core, check=True)
    return core, native


def object_metrics(source, obj):
    columns = subprocess.check_output(['size', obj], text=True).splitlines()[-1].split()
    text, data, bss, total = map(int, columns[:4])
    section = subprocess.check_output(['objdump', '-h', '-j', '.text', obj], text=True).splitlines()
    code = next(int(line.split()[2], 16) for line in section if line.split()[1:2] == ['.text'])
    return {'emitted_c_bytes': source.stat().st_size, 'object_file_bytes': obj.stat().st_size,
            'text_section_bytes': code, 'size_text_bytes': text, 'size_data_bytes': data,
            'size_bss_bytes': bss, 'size_total_bytes': total}


def roles(values):
    return {role: Path(path).resolve() for role, path in (value.split('=', 1) for value in values)}
