"""Call typed, explicitly granted C providers through generated headers."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'provider.vive'


def header_examples(root):
    for entry, symbol, member, argument, provider in (
        ('object', 'vive_object', 'i32', 'w', 'foo'),
        ('alternate', 'vive_object', 'i32', 'w', 'provider_other'),
        ('scalar', 'vive_scalar', 'i32', 'word', 'foo_i1'),
        ('unsigned_field', 'vive_unsigned_field', 'u32', 'w', 'other'),
    ):
        source = root / f'{entry}.vive'
        source.write_text(f'record w repr C value:{member} derive copy forget\n'
                          f'extern c fn send(value:{argument}) -> result:word = {provider}\n'
                          f'fn entry(value:{argument}) -> result:word = send(value)?\n')
        subprocess.run([NATIVE, 'export-many', '--interface', root / f'{entry}.json', source, root / entry,
                        'entry', symbol, '--trust-foreign-module', source], check=True)

    collision = root / 'collision.vive'
    object_source = (root / 'object.vive').read_text()
    for symbol, reason in [('vv_obj_w', 'conflicts with a C type name'),
                           ('vv_buffer', 'conflicts with a C type name'),
                           ('main', 'is reserved by the native runtime')]:
        collision.write_text(object_source.replace('= foo', '= ' + symbol))
        rejected = subprocess.run([NATIVE, 'export', collision, 'entry', 'vive_entry',
                                   '--trust-foreign-module', collision], text=True, capture_output=True)
        assert rejected.returncode and f"'{symbol}' {reason}" in rejected.stderr, rejected.stderr


def frame_symbols(root):
    source = root / 'frames.vive'
    source.write_text("""pub extern c proc receive = vive_reserve_private in x?:word ok x err -
proc read in data:owner x?:word ok data x err data x
  call receive x else refused
  return ok
refused:
  set x 0
  return err
end
proc flip in x?:word ok x err -
  branch yes no
yes:
  set x 1
  return ok
no:
  return err
end
""")
    def export(entry, symbol):
        return subprocess.run([NATIVE, 'export', source, entry, symbol, '--trust-foreign-module', source],
                              text=True, capture_output=True)

    # The unbanked branch and the copied owner both require runtime.h.
    for entry, symbol, conflict in [('flip', 'vive_pair_first', 'vive_pair_first'),
                                    ('read', 'vive_read', 'vive_reserve_private')]:
        result = export(entry, symbol)
        assert result.returncode == 1 and f"'{conflict}' is reserved" in result.stderr, result.stderr
    # A second root can bring runtime declarations into the shared namespace.
    out = root / 'mixed'
    for batch, symbol, conflict in [(['export-many', source, out], 'vive_pair_first', 'vive_pair_first'),
                                    (['export-local', source], 'vive_read', 'vive_reserve_private')]:
        result = subprocess.run([NATIVE, *batch, 'receive', symbol, 'flip', 'vive_flip',
                                 '--trust-foreign-module', source], text=True, capture_output=True)
        assert result.returncode == 1 and f"'{conflict}' is reserved" in result.stderr, result.stderr
        assert not out.exists() and not result.stdout
    # Selecting the provider alone omits the runtime and frees both names.
    bare = export('receive', 'vive_pair_first')
    bare.check_returncode()
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-I', CORE / 'runtime',
                    '-x', 'c', '-c', '-', '-o', root / 'bare.o'], input=bare.stdout, text=True, check=True)


def observed_provider(root):
    source, unit, provider = (root / name for name in ('main.vive', 'main.c', 'provider.c'))
    source.write_text('extern c fn receive() -> value:word = host_reply\n'
                      'fn main() -> value:word = receive()?\n')
    provider.write_text('#include <stdbool.h>\n#include <stdint.h>\n'
                        'bool host_reply(uint64_t *out) { *out = 73; return true; }\n')
    unit.write_bytes(subprocess.check_output([NATIVE, '--observe', source, '--trust-foreign-module', source]))
    program = root / 'observe'
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-pthread', '-DVIVE_OBSERVE=1',
                    '-I', CORE / 'runtime', unit, provider, CORE / 'runtime/runtime.c', '-o', program], check=True)
    result = json.loads(subprocess.check_output([program]))
    assert result['status'] == 'ok' and result['rows'][0]['word'] == 73, result


def check_headers(root, driver, flags):
    source = root / 'headers.c'
    cmd = [*driver, *flags, '-fsyntax-only', source]
    source.write_text('#include "object/vive_object.abi.h"\n#include "scalar/vive_scalar.abi.h"\n'
                      '#include "alternate/vive_object.abi.h"\n'
                      'void providers(void) { (void)&foo; (void)&foo_i1; (void)&provider_other; }\n')
    subprocess.run(cmd, check=True)
    source.write_text('#include "object/vive_object.abi.h"\n#include "unsigned_field/vive_unsigned_field.abi.h"\n')
    incompatible = subprocess.run(cmd, capture_output=True)
    assert incompatible.returncode and b'vv_obj_w' in incompatible.stderr, incompatible.stderr


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        header_examples(root)
        frame_symbols(root)
        observed_provider(root)
        entries = ('twice', 'advance', 'revise', 'observe', 'split', 'at_row')
        export = [NATIVE, 'export-many', '--interface', root / 'api.json', SOURCE, root]
        for name in entries:
            export.extend((name, 'vive_' + name))
        denied = subprocess.run(export, text=True, capture_output=True)
        assert denied.returncode == 1 and 'requires host trust' in denied.stderr, denied.stderr
        subprocess.run([*export, '--trust-foreign-module', SOURCE], check=True)
        compiler = os.environ.get('CC', 'clang')
        flags = ['-O2', '-I', CORE / 'runtime', '-I', root]
        workers = [root / f'vive_{name}.o' for name in entries]
        for worker in workers:
            subprocess.run([compiler, '-std=c11', *flags, '-c', worker.with_suffix('.c'), '-o', worker], check=True)
        for driver in ([compiler, '-std=c11'], [os.environ.get('CXX', 'c++'), '-std=c++20', '-x', 'c++']):
            check_headers(root, driver, flags)
            subprocess.run([*driver, *flags, HERE / 'client.c', '-x', 'none', *workers, '-o', root / 'client'], check=True)
            subprocess.run([root / 'client'], check=True)
        bad = root / 'bad.vive'
        for formal in ('data:slice<i32>', 'edit value:word', 'edit rows:mutview<i32>'):
            bad.write_text(f'extern c fn sum({formal}) -> n:i32 = bad\n')
            result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
            assert result.returncode == 1 and 'noescape' in result.stderr, result.stderr
        for formal, why in [('rows:mutview<i32>', 'live edit input'),
                            ('edit rows:mutview<bool>', 'unrestricted elements')]:
            bad.write_text(f'extern c noescape fn change({formal}) = bad\n')
            result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
            assert result.returncode == 1 and why in result.stderr, result.stderr
        # A plain provider receives a copy. A callback can edit the original state.
        source = """record Item repr C x:u32 derive copy forget
private fn bump(item:Item) -> count:word
  item.x = 9
  return word(item.x)
extern c noescape fn visit(item:Item) -> count:word = host_visit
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
