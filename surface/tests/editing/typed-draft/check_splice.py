# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Test the splice mechanism independently from the recorded model trial."""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

from check import HERE, grade, refused
from surface.tools import edit, resource_edit, typed_draft


def pure(directory):
    cases = json.loads((HERE / 'cases.json').read_text())
    rows = [cases['controls'][1], cases['trial'][1], cases['trial'][0], cases['trial'][2]]
    payloads = ('(n + 1) /* extra candidate comment */', '-n', 'Output(value)+1', '(x-3)+2')
    observations = 0
    for case, payload in zip(rows, payloads, strict=True):
        path = directory / (case['id'] + '.vive')
        original = case['source'].encode('utf-8')
        path.write_bytes(original)
        inspected = edit.inspect(path, case['entry'])
        revision = inspected['revision']
        location = (path, case['entry'], case['line'], case['column'])
        result = typed_draft.splice(*location, payload, expected=revision)
        assert result['status'] == 'candidate' and result['core_admission'] == 'not-run', result
        assert result['body'] == case['prefix'] + payload + case['suffix'], result
        assert path.read_bytes() == original
        verdict = grade(path, case, revision, result['body'])
        assert verdict['result'] == 'accepted', (case['id'], verdict)
        observations += verdict['observations']

    branch = rows[1]
    source = branch['source'].encode('utf-8')
    path = directory / 'branch-focus.vive'
    location = (path, branch['entry'], branch['line'], branch['column'])
    path.write_bytes(source)
    revision = edit.inspect(path, branch['entry'])['revision']
    refused('E_DRAFT_REVISION', lambda: typed_draft.splice(*location, '-n', expected=None))
    # Try adding a statement before the terminator or hiding it in a comment.
    for payload in ('n; return -n', 'n //', '', '/* nothing */'):
        refused('E_DRAFT_FOCUS', lambda: typed_draft.splice(*location, payload, expected=revision))
        assert path.read_bytes() == source
    bad = typed_draft.splice(*location, 'true', expected=revision)
    assert bad['status'] == 'candidate' and path.read_bytes() == source, bad
    refused('S_TYPE', lambda: edit.apply(path, branch['entry'], revision, bad['body']))
    assert path.read_bytes() == source
    path.write_bytes(source.replace(b'module branch_focus;', b'module branch_focus; // moved'))
    refused('E_STALE', lambda: typed_draft.splice(*location, '-n', expected=revision))
    return observations


def provider(directory, lake):
    files = directory / 'provider'
    shutil.copytree(HERE.parent / 'provider-snapshot' / 'fixtures', files)
    path, library = files / 'client.vive', files / 'provider.vive'
    original = path.read_bytes()
    revision = resource_edit.inspect(path, 'choose', library, lake=lake)['revision']
    location = (path, 'choose', 8, 29)
    row = typed_draft.splice(*location, 'Seed(3)', expected=revision, provider=library, lake=lake)
    assert path.read_bytes() == original and row['body'] == '{ return Seed(3); }', row
    edit_kwargs = dict(lake=lake)
    applied = resource_edit.apply(path, 'choose', row['revision'], row['body'], library, **edit_kwargs)
    assert applied['status'] == 'applied' and path.read_bytes() != original, applied
    path.write_bytes(original)
    text = library.read_text()
    assert text.count('set value 0') == 1
    library.write_text(text.replace('set value 0', 'set value 1'))
    refused('E_STALE', lambda: typed_draft.splice(*location, 'Seed(3)', expected=revision,
                                                 provider=library, lake=lake))
    refused('E_STALE', lambda: resource_edit.apply(path, 'choose', row['revision'], row['body'],
                                                  library, **edit_kwargs))
    assert path.read_bytes() == original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    options = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    with tempfile.TemporaryDirectory(prefix='vive-check-splice-') as temp:
        path = Path(temp)
        observations = pure(path)
        provider(path, options.lake)
    print(f'Scalar splice: four published controls with {observations} Reference observations; '
          'four delimiter/empty refusals, missing/stale revision, ordinary type refusal, '
          'fresh and stale provider handoff')


if __name__ == '__main__':
    main()
