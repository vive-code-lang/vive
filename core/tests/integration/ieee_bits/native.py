"""Build the IEEE test libraries using the grants of each source module."""
from concurrent.futures import ThreadPoolExecutor
import ctypes as C
import os
from pathlib import Path
import re
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
STD = CORE/'std'
NATIVE = CORE/'.lake/build/bin/nativeC'


def run(check):
    with tempfile.TemporaryDirectory() as out:
        check(Path(out))


def export(source, dest, *grants):
    subprocess.run([NATIVE, 'export-many', source, dest, '--public-prefix', 'vive_', *grants], check=True)


def library(dest, name='bits', *options):
    target = dest/f'{name}.so'
    subprocess.run([os.getenv('CC', 'cc'), '-shared', '-fPIC', '-O2', '-I', CORE/'runtime',
                    *options, *dest.glob('*.c'), '-o', target], check=True)
    return C.CDLL(str(target))


def word_op(lib, name, inputs=1):
    """Bind a public operation on word inputs with one word result."""
    fn = getattr(lib, 'vive_' + name)
    fn.argtypes = [C.c_uint64] * inputs + [C.POINTER(C.c_uint64)]
    fn.restype = C.c_bool
    return fn


def row_libraries(work, module, checked=None, *, foreign=False):
    """Share one export across C variants and build the checked source without grants."""
    fenv = Path(__file__).with_name('round_flags.c')

    def checked_library():
        export(STD/checked, work/'checked')
        return library(work/'checked', 'checked', fenv)

    source = STD/module
    native = work/'native'
    grants = ['--trust-asm-module', source]
    if foreign:
        grants += ['--trust-foreign-module', source]
    with ThreadPoolExecutor() as pool:
        if checked:
            plain = pool.submit(checked_library)
        export(source, native, *grants)
        optimized = pool.submit(library, native, 'native', fenv)
        portable = pool.submit(library, native, 'portable', fenv, '-DVIVE_DISABLE_ASM')
        yield 'native', optimized.result()
        yield 'portable', portable.result()
        if checked:
            yield 'checked', plain.result()


def check_row_registers(unit):
    # The row kernels use named operands for inputs. Literal numbered Arm
    # registers and x86 vector registers are scratch, including narrow aliases.
    # Test the expanded clobbers even on a host that skips that target.
    def registers(text):
        names = re.findall(r'\b([wxvq]|[xyz]mm|k)(\d+)\b', text)
        bank = {'w': 'x', 'q': 'v', 'xmm': 'zmm', 'ymm': 'zmm'}
        return {bank.get(kind, kind) + number for kind, number in names}

    for block in re.findall(r'__asm__\s+volatile\s*\((.*?)\);', unit.read_text(), re.S):
        body, clobbers = block.rsplit(':', 1)
        missing = registers(body) - registers(clobbers)
        assert not missing, (unit.name, missing)
