"""Match Rust results against the eight independent compound-output cases."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RUST = HERE.parents[3] / 'core/tools/rust_host.py'


def literal(entry, value):
    if isinstance(value, dict):
        fields = ', '.join(f'{k}: {literal(entry, v)}' for k, v in value.items())
        return f'{entry}::values::Payload {{ {fields} }}'
    return str(value).lower()


def match(row):
    entry = row['entry']
    args = ', '.join(literal(entry, v) for v in row['semantic_inputs'])
    reply = row['expected'].get('logical')
    pattern = 'None'
    if reply is not None:
        ty = 'Report' if entry == 'produce_named' else 'Result'
        fields = ', '.join(literal(entry, v) for v in reply['payloads'])
        case = reply['tag'] + (f'({fields})' if fields else '')
        pattern = f'Some({entry}::values::{ty}::{case})'
    return f'  assert!(matches!({entry}::evaluate({args}), {pattern}), "{row["id"]}");'


def main():
    rows = json.loads((HERE / 'CASES.json').read_text())['cases']
    entries = sorted({r['entry'] for r in rows})
    with TemporaryDirectory() as directory:
        work = Path(directory)
        exports = [arg for e in entries for arg in (HERE / 'replies.vive', e, work / f'{e}.rs')]
        subprocess.run([RUST, 'export-many', '--lib-dir', work, *exports], check=True)
        source = [f'pub mod {e};' for e in entries] + ['fn main() {', *map(match, rows), '}']
        (work / 'main.rs').write_text('\n'.join(source))
        subprocess.run([RUST, 'rustc', '-L', work, '--edition=2021', '-O', work / 'main.rs',
                        '-o', work / 'check'], check=True)
        subprocess.run([work / 'check'], check=True)
    print(f'Rust matched {len(rows)} typed results and refusals.')


if __name__ == '__main__':
    main()
