"""Call typed, explicitly granted C providers through generated headers."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'provider.vive'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        export = [NATIVE, 'export-many', '--interface', root / 'api.json',
                  SOURCE, root, 'twice', 'vive_twice', 'advance', 'vive_advance', 'observe', 'vive_observe', 'split', 'vive_split']
        denied = subprocess.run(export, text=True, capture_output=True)
        assert denied.returncode == 1 and 'requires host trust' in denied.stderr, denied.stderr
        subprocess.run([*export, '--trust-foreign-module', SOURCE], check=True)
        compiler = os.environ.get('CC', 'clang')
        flags = ['-O2', '-I', CORE / 'runtime', '-I', root]
        workers = [root / 'vive_twice.o', root / 'vive_advance.o', root / 'vive_observe.o', root / 'vive_split.o']
        for worker in workers:
            subprocess.run([compiler, '-std=c11', *flags, '-c', worker.with_suffix('.c'), '-o', worker], check=True)
        for driver in ([compiler, '-std=c11'], [os.environ.get('CXX', 'c++'), '-std=c++20', '-x', 'c++']):
            subprocess.run([*driver, *flags, HERE / 'client.c', '-x', 'none', *workers, '-o', root / 'client'], check=True)
            subprocess.run([root / 'client'], check=True)
        bad = root / 'bad.vive'
        for formal in ('data:slice<i32>', 'edit value:word'):
            bad.write_text(f'extern c sum({formal}) -> n:i32 = bad\n')
            result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
            assert result.returncode == 1 and 'noescape' in result.stderr, result.stderr
        # A plain provider receives a copy. A callback can edit the original state.
        source = """record Item repr C x:u32 derive copy forget
private fn bump(item:Item) -> count:word
  item.x = 9
  return word(item.x)
extern c noescape visit(item:Item) -> count:word = host_visit
fn inspect(item:Item) -> count:word = visit(item)?
"""
        cmd = [NATIVE, 'export', bad, 'inspect', 'vive_inspect', '--trust-foreign-module', bad]
        bad.write_text(source)
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
        bad.write_text(source.replace('= host_visit', '= host_visit via bump'))
        refused = subprocess.run(cmd, text=True, capture_output=True)
        assert refused.returncode == 1 and 'edit item' in refused.stderr, refused.stderr
    print('Providers observed the same aligned object across a box move and preserved output on refusal.')


if __name__ == '__main__':
    main()
