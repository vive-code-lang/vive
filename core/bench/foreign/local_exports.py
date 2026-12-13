"""Compile independently checked roots into one C caller, including clashing private names."""
import json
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
pub extern c proc adjust = a0 in x:word out?:word ok = out err =
pub proc work in x:word out?:word ok = out err =
  locals box:Box value:word{field}
  sar value x 1 8
{init}  pack box value{extra}
  unpack box value{extra}
  call adjust value out ?
  return ok
end
"""


def read_interface(path, placement, *sources):
    plan = json.loads(path.read_text())
    assert set(map(str, sources)) <= set(plan['sources']), plan
    assert all(root['placement'] == placement for root in plan['exports']), plan
    return {root['symbol']: root for root in plan['exports']}


def check():
    with TemporaryDirectory(prefix='vive-local-exports-') as tmp:
        work = Path(tmp).resolve()
        left, right = work / 'left.vive', work / 'right.vive'
        left.write_text(source(False))
        right.write_text(source(True))
        first = [left, 'work', 'vive_a', '--trust-foreign-module', left]
        second = [right, 'work', 'vive_a_p_0', '--trust-foreign-module', right]

        def generate(*args):
            return subprocess.run([NATIVE, 'export-local', *args], capture_output=True)

        def refused(result, message):
            assert result.returncode == 1 and not result.stdout and message.encode() in result.stderr, result

        report = work / 'interface.json'
        unit = generate('--interface', report, *first, '--from', *second)
        assert unit.returncode == 0, unit.stderr
        roots = read_interface(report, 'embedded', left, right)
        for symbol, path in [('vive_a', left), ('vive_a_p_0', right)]:
            root = roots[symbol]
            assert {w['source'] for w in root['workers']} == {str(path)}, root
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

        def run_client(header, *inputs):
            (work / 'generated.h').write_bytes(header)
            subprocess.run([*cc, *inputs, host, '-o', exe], check=True)
            subprocess.run([exe], check=True)

        run_client(unit.stdout)

        lexical, values = work / 'lexical.vive', work / 'values.vive'
        values.write_text('pub domain N = 0..=7\npub fn echo(n:N):N => n\npub table stops u8\n  1 3\nend\n')
        lexical.write_text('pub import "values.vive" as v (stops as marks)\npub fn run(n:v.N):v.N => v.echo(n)?\n')
        imported = generate('--interface', report, lexical, '--public-prefix', 'vive_')
        assert imported.returncode == 0, imported.stderr
        entries = read_interface(report, 'embedded', lexical, values)
        workers = entries['vive_run']['workers']
        assert any(w['procedure'] == 'echo' and w['source'] == str(values) for w in workers), workers
        assert entries['vive_marks']['workers'][0]['procedure'] == 'stops', entries

        # A transitive replacement resolves imports from its own directory.
        package = work / 'native'
        package.mkdir()
        public = work / 'public.vive'
        public.write_text("""pub import "left.vive" (work)
fn selected(x:word) -> out:word
  invoke work(x, out) ?
  return

pub fn a(x:word) -> out:word
  invoke selected(x, out) ?
  return

pub fn a_p_0(x:word) -> out:word
  invoke a(x, out) ?
  return
""")
        alternate = package / 'implementation.vive'
        alternate.write_text('pub import "provider.vive" (work)\n')
        leaf = package / 'provider.vive'
        leaf.write_text(source(True))
        selection = ['--use-module', left, alternate]
        args = [public, 'work', 'vive_selected', *selection]
        refused(generate(*args, '--trust-foreign-module', left), 'trust')
        chosen = generate(*args, '--trust-foreign-module', leaf, '--from', *first)
        assert chosen.returncode == 0, chosen.stderr

        command = [NATIVE, 'export-many', '--interface', report, public, work,
                   '--public-prefix', 'vive_', *selection, '--trust-foreign-module']
        subprocess.run([*command, leaf], check=True)
        refused(subprocess.run([*command, left], capture_output=True), 'trust')
        roots = read_interface(report, 'external', public, alternate, leaf)
        assert roots.keys() == {'vive_a', 'vive_a_p_0', 'vive_work'}, roots
        workers = {w['procedure']: w for w in roots['vive_a_p_0']['workers']}
        assert workers['selected']['source'] == str(public), workers
        assert workers['work']['source'] == str(leaf), workers
        assert workers['adjust']['source'] == str(leaf) and workers['adjust']['provider'] == 'a0', workers
        files = [f for root in roots.values() for f in root['files']]
        headers = ''.join(f'#include "{f}"\n' for f in files if f.endswith('.abi.h'))
        sources = [work / f for f in files if f.endswith('.c')]
        run_client(headers.encode(), '-Werror=implicit-function-declaration', *sources)

        supplied = generate('--inline-root', 'vive_a', '--host-prototypes', *first, '--from', *second)
        assert supplied.returncode == 0, supplied.stderr
        providers = work / 'providers.h'
        includes = '#include <stdint.h>\n#include <stdbool.h>\n'
        providers.write_text(includes + 'bool a0(uint64_t, uint64_t *);\n')
        host.write_text('#include "providers.h"\n' + host.read_text())
        run_client(supplied.stdout, '-fno-inline', '-Werror=missing-prototypes')
        symbols = subprocess.check_output(['nm', exe], text=True)
        assert 'vv_rt_local_6_vive_a_p_0' not in symbols
        assert 'vv_rt_local_10_vive_a_p_0_p_0' in symbols
        refused(generate('--inline-root', 'vive_unknown', *first), 'unknown local export symbol')
        selected = ['--inline-root', 'vive_a', '--inline-root', 'vive_a_p_0']
        leading = generate('--host-prototypes', *selected, *first, '--from', *second)
        mixed = generate(*selected[:2], '--host-prototypes', *selected[2:], *first, '--from', *second)
        trailing = generate(*selected, '--host-prototypes', *first, '--from', *second)
        assert leading.returncode == mixed.returncode == trailing.returncode == 0, (leading.stderr, mixed.stderr, trailing.stderr)
        assert leading.stdout == mixed.stdout == trailing.stdout
        run_client(leading.stdout, '-fno-inline', '-Werror=missing-prototypes')
        symbols = subprocess.check_output(['nm', exe], text=True)
        assert 'vv_rt_local_6_vive_a_p_0' not in symbols and 'vv_rt_local_10_vive_a_p_0_p_0' not in symbols
        probe = work / 'probe.c'
        probe.write_text('#include "providers.h"\n#include "generated.h"\n')
        wrong = 'bool a0(int64_t, uint64_t *);'
        for prototype, diagnostic in [('', 'a0'), (wrong, 'incompatible Vive provider a0')]:
            providers.write_text(includes + prototype + '\n')
            result = subprocess.run([*cc, '-c', probe, '-o', work / 'probe.o'], capture_output=True)
            assert result.returncode and diagnostic.encode() in result.stderr, result.stderr
        for options in ([], ['--host-prototypes'], ['--inline-root', 'vive_a_p_0']):
            refused(generate(*options, *first, '--from', *second[:3], '--trust-foreign-module', left), 'requires host trust')

        right.write_text("""extern c proc take = a0 in out?:word ok out err -
pub proc work in out?:word ok out err -
  call take out ?
  return ok
end
""")
        assert generate(*second).returncode == 0
        refused(generate(*first, '--from', *second), 'incompatible declarations across exports')
        right.write_text(right.read_text().replace('= a0', '= vive_a'))
        assert generate(*second).returncode == 0
        refused(generate(*first, '--from', *second), 'conflicts with a local export')
    print('Embedded private layouts, signed shifts, providers, refusals and grant isolation passed.')


if __name__ == '__main__':
    check()
