"""Compare grouped byte maps against ordered writes into the same backing."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.loop_report import selected
from core.tests.integration.reference_cases import check_accesses


def cases():
    for name in ("add_shifted", "read_written"):
        for displacement in (0, 1, 15, 16, 32, 64):
            for count in (0, 1, 15, 16, 17, 31, 32, 48, 64, 65):
                for reject in (0, 17, 64):
                    before = bytearray((i * 11 + 5) % 128 for i in range(64))
                    if reject < len(before):
                        before[reject] = 255
                    after = before.copy()
                    last = 999
                    for i in range(count):
                        dst = i + displacement
                        if i >= len(after) or dst >= len(after) or after[i] == 255:
                            result = None
                            break
                        after[dst] = after[i] + 1
                        last = after[i]
                    else:
                        result = last if name == "read_written" else count
                    yield name, bytes(before), displacement, count, result, bytes(after)


def copy_cases():
    offers = selected(CORE / ".lake/build/bin", HERE / "overlap.vive", "copy_nominal")
    assert any(o["kind"] == "lanes" for o in offers), offers
    before = bytes((i * 19 + 7) % 251 for i in range(77))
    for pitch in (0, 1, 2, 5, -2, 2**63 + 1):
        for count in (0, 1, 4, 16, 33, 34):
            after = bytearray(before)
            result = 999
            for i in range(count):
                source = (8 + i * pitch) % 2**64
                target = (10 + i * pitch) % 2**64
                if max(source, target) + 2 > len(after):
                    result = None
                    break
                field = after[source:source + 2]
                result = int.from_bytes(field, "big")
                after[target:target + 2] = field
            yield "copy_pitched", before, pitch % 2**64, count, result, bytes(after)
    for name, stride, width in (("copy_fields", 2, 2), ("copy_strided", 4, 2),
                                ("copy_nominal", 1, 1), ("copy_until", 1, 1), ("copy_before_wrap", 1, 1)):
        if name == "copy_before_wrap":
            arguments = (0, 2**64 - 17, 2**64 - 1)
        else:
            arguments = (0, 1, 2, 5, 19, 32, 2**64 - 1)
        for argument in arguments:
            displacement = 13 if name == "copy_before_wrap" else argument
            for count in (0, 1, 9, 17, 31, 40, 77, 2**64 - 1):
                after = bytearray(before)
                result = 999
                for i in range(count):
                    if name == "copy_before_wrap" and i + argument >= 2**64:
                        result = None
                        break
                    at = i * stride
                    target = displacement + at
                    if target + width > len(after):
                        result = None
                        break
                    field = after[at:at + width]
                    result = int.from_bytes(field, "big")
                    after[target:target + width] = field
                    if name == "copy_until" and result >= 190:
                        result = None
                        break
                yield name, before, argument, count, result, bytes(after)


def entry_checks(compiler, cc, work):
    samples = [
        (HERE / "expand_match.vive", "expand_match",
         "0, n, 3", "next == n + 3 && bytes[n + 2] == bytes[(n - 1) % 3]"),
        (HERE / "overlap.vive", "add_shifted", "1, n", "next == n && bytes[n] == n + 3"),
    ]
    for source, name, arguments, completed in samples:
        generated = subprocess.check_output(
            [compiler, "export", source, name, "vive_entry"], text=True)
        unit = work / "entry.c"
        unit.write_text('''#include "vive_core.h"
static unsigned checks;
static bool observe(const void *a, size_t n, const void *b, size_t m) {
    ++checks;
    return vv_byte_ranges_overlap(a, n, b, m);
}
#define vv_byte_ranges_overlap observe
''' + generated + f'''
int main(void) {{
    unsigned first = 0;
    for (size_t n = 16; n <= 128; n *= 2) {{
        uint8_t bytes[131] = {{3, 5, 7}};
        uint64_t next = 0;
        checks = 0;
        if (!vive_entry(bytes, n + 3, {arguments}, &next) || !({completed})) return 1;
        if (n == 16) first = checks;
        if (checks != first) return 2;
    }}
    return 0;
}}
''')
        exe = work / "entry"
        subprocess.run([cc, "-std=c11", "-O3", "-I", CORE / "runtime", unit, "-o", exe], check=True)
        subprocess.run([exe], check=True)


def long_fill(cc, work):
    # Compute the byte on the copied path after a long chain of backward jumps.
    source = work / 'fill.vive'
    n = 65_536
    jumps = f'  jump j{n}\n' + ''.join(f'j{i}:\n  jump j{i-1}\n' for i in range(1, n+1)) + 'j0:\n'
    source.write_text('pub proc fill in data:mutbytes start:word count:word result?:word ok = result err =\n'
                      '  locals i:word value:word\n  set i start\nnext:\n  lt i count else done\n' +
                      jumps + '  add value count 7\n  bytes.store data i value ?\n  add i i 1\n  jump next\n'
                      'done:\n  set result i\n  return ok\nend\n')
    check_accesses(CORE, cc, work, source, [
        ('fill', b'xy', 1, 2, 2, b'x\x09'),
        ('fill', b'x', 1, 2, None, b'x'),
    ])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-overlapping-lanes-") as tmp:
        cc = os.environ.get("CC", "cc")
        check_accesses(CORE, cc, Path(tmp), HERE / "overlap.vive", [*cases(), *copy_cases()])
        long_fill(cc, Path(tmp))
        entry_checks(CORE / ".lake/build/bin/nativeC", cc, Path(tmp))
