"""Build the native Lean pass actors and restore their original checked programs."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile

from benchmarks.toolchain_sources import issuer_lock, prepare_core, restore_program

HERE = Path(__file__).resolve().parent
BASE = '674f45952ec5194c0802c56c00fdd4cf22bbc03c'
PUBLIC_SOLVER = '074e5093265f7db6ff231bdbe16867b93e8ee525'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
PORTS = {'png': ('ports/ffmpeg/png_file.vive', 'png_file_crc'),
         'unary': ('core/std/bit_reader.vive', 'bits_unary_continue')}


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def source_at(repo, revision, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{revision}:{path}'], text=True)


def solver(repo, role):
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'WordSolver.lean'
        file.write_text(source_at(repo, PUBLIC_SOLVER, 'core/Vive/Values/WordNarrow.lean'))
        subprocess.run(['git', 'apply', HERE / (role + '.patch')], cwd=tmp, check=True)
        return file.read_text()


def driver(unified):
    source = (HERE / 'NarrowPass.lean').read_text()
    if unified:
        source = source.replace('import Vive.Values.Check', 'import Vive.Compiler.Load')
        source = source.replace('Vive.Values', 'Vive.Core')
        source = source.replace('IO.ofExcept (check (← readProgram path))', 'Vive.Compiler.load path')
    return source


def actor(cache, role, core, lake):
    folder = cache / 'native' / role
    config = ['name = "word_pass"', 'version = "0.1.0"', '[[require]]', 'name = "vive"',
              'path = ' + json.dumps(str(core.resolve()))]
    config.extend(['[[lean_exe]]', 'name = "wordPass"', 'root = "NarrowPass"'])
    write(folder / 'NarrowPass.lean', driver(role == 'after'))
    write(folder / 'lean-toolchain', (core / 'lean-toolchain').read_text())
    write(folder / 'lakefile.toml', '\n'.join(config) + '\n')
    subprocess.run([lake, 'build', 'wordPass'], cwd=folder, check=True)
    return folder / '.lake/build/bin/wordPass'


def programs(repo, cache, cases, unified):
    folder = cache / 'programs' / ('core' if unified else 'storage')
    result = {}
    for name in cases:
        if name in PORTS:
            rel, target = PORTS[name]
            restore_program(repo, BASE, rel, folder, unified=unified)
        else:
            target, rel = 'narrow', 'fixtures/' + name + '.vive'
            body = (HERE / rel).read_text()
            write(folder / rel, body.replace('import storage\n', '') if unified else body)
        result[name] = (folder / rel, target)
    return result


def patched_actor(args, role):
    unified = role == 'small-rescan'
    revision = AFTER if unified else BASE
    patch = 'small-rescan.patch' if unified else 'reference-history.patch'
    donor = args.core if unified else args.history_core
    core = prepare_core(args.repo, args.cache / ('integer-' + role), revision,
                        base=revision, patch=HERE / patch)
    with issuer_lock(core.parent / 'pass-actor'):
        if donor and not (core / '.lake').exists():
            shutil.copytree(donor / '.lake', core / '.lake')
        if not unified:
            write(core / 'Vive/Values/WordNarrow.lean', solver(args.repo, role))
        write(core / 'NarrowPass.lean', driver(unified))
        config = source_at(args.repo, revision, 'core/lakefile.toml')
        write(core / 'lakefile.toml', config + '\n[[lean_exe]]\nname = "narrowPass"\nroot = "NarrowPass"\n')
        subprocess.run([args.lake, 'build', 'narrowPass'], cwd=core, check=True)
    return core / '.lake/build/bin/narrowPass'


def products(args, roles, cases):
    paths = {'before': args.before_core, 'after': args.core}
    revisions = {'before': BEFORE, 'after': AFTER}
    result = {}
    for role in roles:
        if role in ('first', 'worklist', 'small-rescan'):
            binary = patched_actor(args, role)
        else:
            core = paths[role] or prepare_core(args.repo, args.cache, revisions[role])
            binary = actor(args.cache, role, core, args.lake)
        result[role] = (binary, programs(args.repo, args.cache, cases, role in ('after', 'small-rescan')))
    return result
