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
        source.write_text(f'pub record w repr C value:{member} derive copy forget\n'
                          f'extern c fn send(value:{argument}) -> result:word = {provider}\n'
                          f'pub fn entry(value:{argument}) -> result:word => send(value)?\n')
        subprocess.run([NATIVE, 'export-many', '--interface', root / f'{entry}.json', source, root / entry,
                        'entry', symbol, '--trust-foreign-module', source], check=True)

    collision = root / 'collision.vive'
    object_source = (root / 'object.vive').read_text()
    for symbol, reason in [('vv_obj_w', 'conflicts with a C type name'),
                           ('vv_buffer', 'conflicts with a C type name'),
                           ('vv_rt_init', 'is reserved by the native runtime'),
                           ('main', 'is reserved by the native runtime')]:
        collision.write_text(object_source.replace('= foo', '= ' + symbol))
        rejected = subprocess.run([NATIVE, 'export', collision, 'entry', 'vive_entry',
                                   '--trust-foreign-module', collision], text=True, capture_output=True)
        assert rejected.returncode and f"'{symbol}' {reason}" in rejected.stderr, rejected.stderr


def frame_symbols(root):
    source = root / 'frames.vive'
    source.write_text("""pub extern c proc receive = vive_reserve_private in x?:word ok x err -
pub extern c proc offset = vv_loop_offset in x:word down:bool y:word z?:word ok x down y z err x down y
record Cell allocator c vv_object_allocate vv_workspace_free value:word
pub fn storage() -> n:word
  let data:buffer<Cell>
  buffer.init(data, 1)?
  n = data.capacity
  drop data
pub proc read in data:owner x?:word ok data x err data x
  call receive x else refused
  return ok
refused:
  set x 0
  return err
end
pub proc flip in x?:word ok x err -
  branch yes no
yes:
  set x 1
  return ok
no:
  return err
end
""")
    # Neither the copied owner nor the branch can take names from the provider
    # or another public entry in the same translation unit.
    unit = subprocess.check_output([NATIVE, 'export-local', source, 'receive', 'vive_pair_first',
                                    'read', 'vive_init', 'flip', 'vive_allocation_policy',
                                    'offset', 'vive_offset', 'storage', 'vive_storage',
                                    '--trust-foreign-module', source], text=True)
    # The owner and custom allocator select runtime headers whose private
    # functions once took these calls away from the linked providers.
    provider = root / 'providers.c'
    provider.write_text("""#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
unsigned releases;
void *vv_object_allocate(size_t bytes, size_t alignment) {
    static unsigned calls;
    (void)alignment;
    return ++calls == 1 ? NULL : malloc(bytes);
}
void vv_workspace_free(void *p) { ++releases; free(p); }
bool vv_loop_offset(uint64_t x, bool down, uint64_t y, uint64_t *out) {
    *out = 100 + (down ? x - y : x + y);
    return true;
}
""")
    caller = root / 'mixed.c'
    caller.write_text(unit + """
extern unsigned releases;
bool vive_reserve_private(uint64_t *out) { *out = 41; return true; }
int main(void) {
    uint64_t out;
    return !(vive_pair_first(&out) && out == 41 && vive_init(NULL, 0, &out) && out == 41
             && vive_allocation_policy(&out) && out == 1
             && vive_offset(1, false, 2, &out) && out == 103
             && !vive_storage(&out) && out == 103
             && vive_storage(&out) && out == 1 && releases == 1);
}
""")
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-pthread', '-I', CORE / 'runtime',
                    caller, provider, CORE / 'runtime/runtime.c', '-o', root / 'mixed'], check=True)
    subprocess.run([root / 'mixed'], check=True)


def observed_provider(root):
    source, unit, provider = (root / name for name in ('main.vive', 'main.c', 'provider.c'))
    source.write_text("""import std.channel
extern c fn receive() -> value:word = host_reply
extern c proc match_word = vive_channel_matches in n:word ok n err n
pub proc main in value?:word @tx ok value err -
  channel.close-tx
  call match_word 42 ?
  call receive value ?
  return ok
end
""")
    provider.write_text('#include <stdbool.h>\n#include <stdint.h>\n'
                        'bool vive_channel_matches(uint64_t n) { return n == 42; }\n'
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
        for formal in ('data:i32[]', 'edit value:word', 'edit rows:mutview<i32>'):
            bad.write_text(f'extern c fn sum({formal}) -> n:i32 = bad\n')
            result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
            assert result.returncode == 1 and 'noescape' in result.stderr, result.stderr
        for formal, why in [('rows:mutview<i32>', 'live edit input'),
                            ('edit rows:mutview<bool>', 'unrestricted elements')]:
            bad.write_text(f'extern c noescape fn change({formal}) = bad\n')
            result = subprocess.run([VIVE, 'check', bad], text=True, capture_output=True)
            assert result.returncode == 1 and why in result.stderr, result.stderr
        # A plain provider receives a copy. A callback can edit the original state.
        source = """pub record Item repr C x:u32 derive copy forget
fn bump(edit item:Item) -> count:word
  item.x = 9
  return word(item.x)
extern c noescape fn visit(item:Item) -> count:word = host_visit
pub fn inspect(item:Item) -> count:word => visit(item)?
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
