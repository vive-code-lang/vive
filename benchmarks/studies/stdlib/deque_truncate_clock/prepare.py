"""Restore the measured truncate sources and link their original native consumers."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from benchmarks.studies.stdlib.deque_transfer_clock.wrap_products import link_driver

PINS = json.loads((HERE / 'sources.json').read_text())
FROZEN = {'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
          'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
KINDS = ('suffix_word', 'suffix_owner')
CFLAGS = ['-O3', '-std=c11', '-march=x86-64-v3']


def source(args, role):
    tree = args.cache / 'truncate-sources' / role
    with issuer_lock(tree):
        if not tree.exists():
            with tempfile.TemporaryDirectory(dir=tree.parent) as temp:
                staged = Path(temp) / 'source'
                staged.mkdir()
                paths = [*PINS['paths'], 'core/bench/deque-truncate/controls/fixed-owner.patch']
                archive(args.repo, PINS['public'], paths, staged)
                if role == 'fixed':
                    archive(args.repo, PINS['fixed_builder'], ['core/bench/owned-vector/paired_lifecycle.py'], staged)
                    apply_patch(staged, HERE / 'fixed-deque.patch')
                    apply_patch(staged, staged / 'core/bench/deque-truncate/controls/fixed-owner.patch')
                if role == 'runs':
                    archive(args.repo, PINS['public'], ['core/bench/deque-truncate/Suffix.lean'], staged)
                    apply_patch(staged, HERE / 'two-forward-runs.patch')
                builder = staged / 'core/bench/owned-vector/paired_lifecycle.py'
                text = builder.read_text()
                old = 'run("git", "-C", CORE, "rev-parse", "HEAD").stdout.strip()'
                if text.count(old) != 1:
                    raise ValueError('historical builder does not contain its source metadata field')
                builder.write_text(text.replace(old, '(CORE.parent / "source-revision").read_text().strip()'))
                (staged / 'source-revision').write_text(PINS['sources'][role] + '\n')
                staged.rename(tree)
    return tree


def original_worker(tree, output):
    here = tree / 'core/bench/deque-truncate'
    sys.path.insert(0, str(tree / 'core/bench/owned-vector'))
    import paired_lifecycle
    environment = paired_lifecycle.build(output, here, dict(zip(KINDS, (False, True))))
    (output / 'environment.json').write_text(json.dumps(environment, indent=2) + '\n')


def compiler(args, role, arm):
    historical = PINS['runs_issuer'] if role in ('masked','runs') else PINS['issuer']
    revision = historical if arm == 'historical' else FROZEN[arm]
    supplied = getattr(args, arm + '_core', None)
    if supplied:
        core = supplied.resolve()
        stamp = core.parent / 'revision'
        actual = (stamp.read_text().strip() if stamp.exists() else
                  subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip())
        if actual != revision:
            raise ValueError(f'{arm} compiler has revision {actual}, expected {revision}')
        return core
    core = prepare_core(args.repo, args.issuers or args.cache, revision)
    programs = ['nativeC','vive'] if arm == 'historical' else ['nativeC']
    with issuer_lock(core / '.lake/build/bin/nativeC'):
        if any(not (core / '.lake/build/bin' / name).exists() for name in programs):
            subprocess.run([args.lake, 'build', *programs], cwd=core, check=True)
    return core


def issued(args, role, arm='historical'):
    output = args.cache / 'truncate-products' / role / arm
    with issuer_lock(output):
        if output.exists():
            return output
        core = compiler(args, role, arm)
        with tempfile.TemporaryDirectory(dir=output.parent) as temp:
            staged = Path(temp) / 'products'
            tree = staged / 'project'
            shutil.copytree(source(args, role), tree)
            if arm == 'after':
                for path in tree.rglob('*.vive'):
                    path.write_bytes(path.read_bytes().replace(b'import storage\n', b''))
            (tree / 'core/runtime').symlink_to(core / 'runtime', target_is_directory=True)
            bins = tree / 'core/.lake/build/bin'
            bins.mkdir(parents=True)
            for name in ('nativeC','vive'):
                exe = core / '.lake/build/bin' / name
                if exe.exists():
                    (bins / name).symlink_to(exe)
            if arm == 'historical':
                subprocess.run([sys.executable, '-I', '-S', __file__, 'worker', tree, staged], check=True,
                               env=os.environ | {'CC': args.cc, 'RUSTC': args.rustc})
            else:
                driver = tree / 'core/bench/owned-vector/driver.c'
                entry = tree / 'core/bench/deque-truncate/workload.vive'
                for kind in KINDS:
                    symbol, unit, obj = 'vive_' + kind, staged / (kind + '.c'), staged / (kind + '.o')
                    unit.write_bytes(subprocess.check_output([bins / 'nativeC', 'export', entry, kind, symbol]))
                    subprocess.run([args.cc, *CFLAGS, '-I', core / 'runtime', '-DVIVE_OBSERVE=0',
                                    '-c', unit, '-o', obj], check=True)
                    link_driver(args.cc, CFLAGS, driver, staged, kind, 'vive', symbol, obj)
            staged.rename(output)
    return output


def cpp(args, role):
    layout = 'fixed' if role == 'fixed' else 'slice'
    output = args.cache / 'truncate-cpp' / layout
    with issuer_lock(output):
        if output.exists():
            return output
        with tempfile.TemporaryDirectory(dir=output.parent) as temp:
            staged = Path(temp) / 'cpp'
            staged.mkdir()
            flags = ['-O3', '-std=c++20', '-march=x86-64-v3']
            if layout == 'fixed':
                flags.append('-DFIXED_OWNER')
            obj = staged / 'control.o'
            subprocess.run([args.cxx, *flags, '-c', HERE / 'control.cpp', '-o', obj], check=True)
            driver = source(args, role) / 'core/bench/owned-vector/driver.c'
            for kind in KINDS:
                link_driver(args.cc, CFLAGS, driver, staged, kind, 'cpp', 'run_' + kind, obj, linker=args.cxx)
            subprocess.run([args.cxx, *flags, '-DCHECK_SETTLEMENT', '-fPIC', '-shared',
                            HERE / 'control.cpp', '-o', staged / 'settlement.so'], check=True)
            staged.rename(output)
    return output


if __name__ == '__main__':
    _, command, tree, output = sys.argv
    if command != 'worker':
        raise ValueError(command)
    original_worker(Path(tree), Path(output))
