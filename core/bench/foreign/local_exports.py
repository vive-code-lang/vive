"""Compile independently checked roots into one C caller, including clashing private names."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
NATIVE = CORE / '.lake/build/bin/nativeC'


def source(padded):
    field = ' pad:word' if padded else ''
    extra = ' pad' if padded else ''
    init = '  set pad 0\n' if padded else ''
    # The provider name also occurs as a worker parameter.
    return f"""record Box value:word{field}
private foreign trusted nounwind proc adjust c a0 in x:word out?:word ok = out err =
proc work in x:word out?:word ok = out err =
  locals box:Box value:word{field}
  sar value x 1 8
{init}  pack box value{extra}
  unpack box value{extra}
  call adjust value out ?
  return ok
end
"""


def check():
    with TemporaryDirectory(prefix='vive-local-exports-') as tmp:
        work = Path(tmp)
        left, right = work / 'left.vive', work / 'right.vive'
        left.write_text(source(False))
        right.write_text(source(True))
        first = [left, 'work', 'vive_a', '--trust-foreign-module', left]
        second = [right, 'work', 'vive_a_p_0', '--trust-foreign-module', right]

        def generate(*args):
            return subprocess.run([NATIVE, 'export-local', *args], capture_output=True)

        def refused(result, message):
            assert result.returncode == 1 and not result.stdout and message.encode() in result.stderr, result

        unit = generate(*first, '--from', *second)
        assert unit.returncode == 0, unit.stderr
        (work / 'generated.h').write_bytes(unit.stdout)
        host = work / 'host.c'
        host.write_text("""#include "generated.h"
bool a0(uint64_t x, uint64_t *out) {
    if (!x) return false;
    *out = x + 3;
    return true;
}
int main(void) {
    uint64_t out = 99;
    if (!vive_a(4, &out) || out != 5) return 1;
    if (!vive_a_p_0(128, &out) || out != UINT64_MAX - 60) return 2;
    return vive_a(0, &out) || out != UINT64_MAX - 60;
}
""")
        exe = work / 'check'
        cc = [os.getenv('CC', 'cc'), '-std=c11', '-O2', '-Werror=redundant-decls', '-I', CORE / 'runtime']
        subprocess.run([*cc, host, '-o', exe], check=True)
        subprocess.run([exe], check=True)

        supplied = generate('--inline-root', 'vive_a', '--host-prototypes', *first, '--from', *second)
        assert supplied.returncode == 0, supplied.stderr
        (work / 'generated.h').write_bytes(supplied.stdout)
        providers = work / 'providers.h'
        includes = '#include <stdint.h>\n#include <stdbool.h>\n'
        providers.write_text(includes + 'bool a0(uint64_t, uint64_t *);\n')
        host.write_text('#include "providers.h"\n' + host.read_text())
        subprocess.run([*cc, '-fno-inline', '-Werror=missing-prototypes', host, '-o', exe], check=True)
        subprocess.run([exe], check=True)
        symbols = subprocess.check_output(['nm', exe], text=True)
        assert 'vv_local_6_vive_a_p_0' not in symbols
        assert 'vv_local_10_vive_a_p_0_p_0' in symbols
        refused(generate('--inline-root', 'vive_unknown', *first), 'unknown local export symbol')
        # A transitive replacement resolves imports from its own directory.
        package = work / "native"
        package.mkdir()
        public = work / "public.vive"
        public.write_text("import left.vive\n")
        alternate = package / "implementation.vive"
        alternate.write_text("import provider.vive\n")
        leaf = package / "provider.vive"
        leaf.write_text(source(True))
        args = [public, "work", "vive_selected", "--use-module", left, alternate]
        refused(generate(*args, "--trust-foreign-module", left), "trust")
        chosen = generate(*args, "--trust-foreign-module", leaf, "--from", *first)
        assert chosen.returncode == 0, chosen.stderr
        selected = ['--inline-root', 'vive_a', '--inline-root', 'vive_a_p_0']
        leading = generate('--host-prototypes', *selected, *first, '--from', *second)
        mixed = generate(*selected[:2], '--host-prototypes', *selected[2:], *first, '--from', *second)
        trailing = generate(*selected, '--host-prototypes', *first, '--from', *second)
        assert leading.returncode == mixed.returncode == trailing.returncode == 0, (leading.stderr, mixed.stderr, trailing.stderr)
        assert leading.stdout == mixed.stdout == trailing.stdout
        (work / 'generated.h').write_bytes(leading.stdout)
        subprocess.run([*cc, '-fno-inline', '-Werror=missing-prototypes', host, '-o', exe], check=True)
        subprocess.run([exe], check=True)
        symbols = subprocess.check_output(['nm', exe], text=True)
        assert 'vv_local_6_vive_a_p_0' not in symbols and 'vv_local_10_vive_a_p_0_p_0' not in symbols
        probe = work / 'probe.c'
        probe.write_text('#include "providers.h"\n#include "generated.h"\n')
        wrong = 'bool a0(int64_t, uint64_t *);'
        for prototype, diagnostic in [('', 'a0'), (wrong, 'incompatible Vive provider a0')]:
            providers.write_text(includes + prototype + '\n')
            result = subprocess.run([*cc, '-c', probe, '-o', work / 'probe.o'], capture_output=True)
            assert result.returncode and diagnostic.encode() in result.stderr, result.stderr
        for options in ([], ['--host-prototypes'], ['--inline-root', 'vive_a_p_0']):
            refused(generate(*options, *first, '--from', *second[:3], '--trust-foreign-module', left), 'requires host trust')

        right.write_text("""private foreign trusted nounwind proc take c a0 in out?:word ok out err -
proc work in out?:word ok out err -
  call take out ?
  return ok
end
""")
        assert generate(*second).returncode == 0
        refused(generate(*first, '--from', *second), 'incompatible declarations across exports')
        right.write_text(right.read_text().replace('c a0', 'c vive_a'))
        assert generate(*second).returncode == 0
        refused(generate(*first, '--from', *second), 'conflicts with a local export')
    print('Embedded private layouts, signed shifts, providers, refusals and grant isolation passed.')


if __name__ == '__main__':
    check()
