"""Check slots.find through the Core C exporter and directly at guard pages."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

def provider_boundary(native, tmp, flags):
    leaf=tmp/'foreign.vive'
    source=('private foreign trusted nounwind proc leaf c vv_slots_find in value:word out?:word ok value out err value\n'
            'proc entry in value:word out?:word ok value out err value\n  call leaf value out -> done refused\ndone:\n  return ok\nrefused:\n  return err\nend\n')
    argv=[native,'export',leaf,'entry','vive_read_word','--trust-foreign-module',leaf]
    for symbol in ("vv_slots_find", "vv_byte_mismatch", "vv_byte_word_mismatch", "vv_fill_uniform", "vv_fill_ends"):
        leaf.write_text(source.replace('vv_slots_find', symbol))
        refusal = subprocess.run(argv, capture_output=True, text=True)
        assert refusal.returncode == 1 and not refusal.stdout and f"'{symbol}' conflicts" in refusal.stderr, refusal
    leaf.write_text(source.replace('c vv_slots_find ', 'c vv_slots_find_external '))
    unit=tmp/'foreign.c'
    unit.write_bytes(subprocess.check_output(argv))
    provider=tmp/'provider.c'
    provider.write_text('#include <stdbool.h>\n#include <stdint.h>\n'
        'extern bool vive_read_word(uint64_t, uint64_t *);\n'
        'bool vv_slots_find_external(uint64_t x, uint64_t *out) { *out = x ^ 90; return true; }\n'
        'int main(void) { uint64_t out=0; return !(vive_read_word(37,&out) && out==(37^90)); }\n')
    exe=tmp/'provider'
    subprocess.run([os.getenv('CC','cc'),'-std=c11',*flags,'-I',CORE/'runtime',unit,provider,'-o',exe],check=True)
    subprocess.run([exe],check=True)
    print('slots.find runtime symbol refused before emission; neighboring trusted provider linked and returned its result')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        native = CORE/'.lake/build/bin/nativeC'
        unit = tmp/'unit.c'
        unit.write_bytes(subprocess.check_output([native,'export',HERE/'probe.vive','slot_probe','vive_search']))
        flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
        provider_boundary(native,tmp,flags)
        exe = tmp/'edges'
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',
                        unit,HERE/'edges.c','-o',exe],check=True)
        subprocess.run([exe],check=True)
        wrong=tmp/'wrong.vive'
        wrong.write_text('proc wrong in source:bytes pos?:word ok = pos err =\n'
                         '  slots.find pos source 0 8\n  return ok\nend\n')
        rejected=subprocess.run([native,'export',wrong,'wrong','unused'],text=True,capture_output=True)
        assert rejected.returncode==1 and 'not indexed storage' in rejected.stderr, rejected.stderr
        print('non-slot input rejected')
