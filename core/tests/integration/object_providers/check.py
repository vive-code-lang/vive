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
                  SOURCE, root, 'twice', 'vive_twice']
        denied = subprocess.run(export, text=True, capture_output=True)
        assert denied.returncode == 1 and 'requires host trust' in denied.stderr, denied.stderr
        subprocess.run([*export, '--trust-foreign-module', SOURCE], check=True)
        compiler = os.environ.get('CC', 'clang')
        flags = ['-O2', '-I', CORE / 'runtime', '-I', root]
        worker = root / 'worker.o'
        subprocess.run([compiler, '-std=c11', *flags, '-c', root / 'vive_twice.c', '-o', worker], check=True)
        for driver in ([compiler, '-std=c11'], [os.environ.get('CXX', 'c++'), '-std=c++20', '-x', 'c++']):
            subprocess.run([*driver, *flags, HERE / 'client.c', '-x', 'none', worker, '-o', root / 'client'], check=True)
            subprocess.run([root / 'client'], check=True)
        bad = root / 'bad.vive'
        bad.write_text('extern c sum(data:slice<i32>) -> n:i32 = bad\n')
        result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
        assert result.returncode == 1 and 'noescape' in result.stderr, result.stderr
    print('Providers observed the same aligned object across a box move and preserved output on refusal.')


if __name__ == '__main__':
    main()
