"""Exercise borrowed Rust callbacks on the independent projection cases."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.component.test_host_fields import HERE, SOURCE, cases


def rust(data):
    """Construct the backing types in callbacks.rs, preserving exact UTF-8."""
    if isinstance(data, list):
        return 'vec![' + ','.join(map(rust, data)) + ']'
    if isinstance(data, str):
        return 'String::from_utf8(' + rust(list(data.encode())) + ').unwrap()'
    if not isinstance(data, dict):
        return str(data).lower()
    for name, flag in (('value', 'ready'), ('name', 'desc')):
        if name in data or name + '_sequence' in data:
            values = data.get(name + '_sequence') or [data[name]]
            return f'Field::new({rust(values)}, {rust(data[flag])})'
    for left, right in (('primary', 'mirror'), ('rows', 'mirrors'), ('fields', 'desc')):
        if right in data:
            return f'({rust(data[left])}, {rust(data[right])})'
    field, = data.values()
    return rust(field)


def check(out):
    static = list(cases('behaviors'))
    changing = list(cases('native_only_effect_controls'))
    entries = sorted({entry for _, entry, *_ in static + changing})
    args = [item for entry in entries for item in (SOURCE, entry, out / (entry + '.rs'))]
    tools = ROOT / 'core/tools/rust_host.py'
    subprocess.run([tools, 'export-many', '--lib-dir', out, *args], check=True)
    code = [(HERE / 'callbacks.rs').read_text(), 'fn main() {']
    expected = {}
    for row, entry, hosts, inputs, value in static + changing:
        args = ['&' + rust(host) for host in hosts] + list(map(rust, inputs))
        code.append(f'println!("{{:?}}", {entry}::evaluate::<Binding>({", ".join(args)}));')
        trace = row.get('expected_native_callback_trace', row.get('expected_callback_trace'))
        result = 'None' if value is None else f'Some({rust(value)})'
        expected[entry + '/' + row['id']] = trace + [result]
    driver = out / 'calls.rs'
    driver.write_text('\n'.join([*code, '}']))
    binary = out / 'calls'
    subprocess.run([tools, 'rustc', '--edition=2021', '-Copt-level=2', driver, '-o', binary],
                   check=True, env={**os.environ, 'VIVE_RUST_LIB_DIR': str(out)})
    lines = subprocess.check_output([binary], text=True).splitlines()
    for (label, want), line in zip(expected.items(), lines, strict=True):
        got = line.split('\t')
        if got != want:
            raise ValueError(f'{label}: expected {want}, observed {got}')
    print(f'Passed {len(static)} static and {len(changing)} native-only host histories.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
