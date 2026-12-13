"""Match Rust products and variants against the original logical values."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT.parents[2] / 'core/tools/rust_host.py'


def scalar(value):
    return str(value).lower()


def variant(entry, value):
    if not isinstance(value, dict):
        return scalar(value)
    if 'tag' in value:
        tag = value['tag']
        fields = ', '.join(variant(entry, v) for v in value['payloads'])
        ty = 'Result' if tag in ('Ok', 'Err') else 'Report'
        return f'{entry}::values::{ty}::{tag}' + (f'({fields})' if fields else '')
    fields = ', '.join(f'{k}: {scalar(v)}' for k, v in value.items())
    return f'{entry}::values::Payload {{ {fields} }}'


def product(entry, records, ty, words):
    if ty not in records:
        value = next(words)
        return scalar(bool(value) if ty == 'Bool' else value)
    fields = ', '.join(f'{k}: {product(entry, records, t, words)}' for k, t in records[ty])
    return f'{entry}::values::{ty.split(".")[-1]} {{ {fields} }}'


def unrepresentable(value):
    if not isinstance(value, dict):
        return False
    invalid = {'invalid_tag_word', 'invalid_ready_word', 'invalid_padding_words'}
    return bool(invalid & value.keys()) or any(unrepresentable(x) for x in value.get('payloads', []))


def assertions(folder, layout):
    rows = json.loads((folder / 'CASES.json').read_text())['cases']
    for row in rows:
        entry, expected = row['entry'], row['expected']
        pattern = 'None'
        if 'flat_inputs' in row:
            decl, records = layout['entries'][entry], layout['records']
            # Invalid booleans and oversized bytes cannot inhabit these Rust types.
            if any((t == 'Bool' and n not in (0, 1)) or (t == 'shapes.Byte' and n > 255)
                   for t, n in zip(decl['input_types'], row['flat_inputs'])):
                continue
            words = iter(row['flat_inputs'])
            args = ', '.join(product(entry, records, t, words) for _, t in decl['parameters'])
            if expected['status'] == 'returned':
                value = product(entry, records, decl['result'], iter(expected['flat_result']))
                pattern = f'Some({value})'
        else:
            values = row.get('logical_inputs', row.get('semantic_inputs'))
            # Rust has no invalid enum tags, padding arguments or invalid Bool values.
            if any(unrepresentable(v) for v in values):
                continue
            args = ', '.join(variant(entry, v) for v in values)
            if expected['status'] == 'ok':
                pattern = f'Some({variant(entry, expected["logical"])})'
        yield entry, f'  assert!(matches!({entry}::evaluate({args}), {pattern}), "{row["id"]}");'


def main():
    layout = json.loads((ROOT / 'native/LAYOUT.json').read_text())
    checks, entries = [], {}
    for path in ['native/products.vive', 'native-outcomes/replies.vive', 'native-outcome-inputs/consume.vive']:
        file = ROOT / path
        for entry, assertion in assertions(file.parent, layout):
            entries[entry] = file
            checks.append(assertion)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        exports = [arg for e, file in entries.items() for arg in (file, e, work / f'{e}.rs')]
        subprocess.run([RUST, 'export-many', '--lib-dir', work, *exports], check=True)
        source = [f'pub mod {e};' for e in entries] + ['fn main() {', *checks, '}']
        (work / 'main.rs').write_text('\n'.join(source))
        subprocess.run([RUST, 'rustc', '-L', work, '--edition=2021', '-O', work / 'main.rs',
                        '-o', work / 'check'], check=True)
        subprocess.run([work / 'check'], check=True)
    print(f'Rust matched {len(checks)} typed results and refusals.')


if __name__ == '__main__':
    main()
