# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Reproduce a real two-field document history, including the independent clocks."""
from pathlib import Path
import base64
import subprocess
import sys

def execute(exe, *args):
    lines = subprocess.check_output([exe, *args], text=True).splitlines()
    return dict(line.split(' ', 1) for line in lines)

def frame(result, field):
    return result[field].split()[0]

def text_cid(value):
    return 'b' + base64.b32encode(bytes.fromhex(value)).decode().rstrip('=').lower()

def check(create, update):
    version = 'bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq'
    first = execute(create, version, 'name', 'string', 'John', 'age', 'int', '27')
    docid = first['docid']
    changed_age = execute(update, version, docid, 'age', 'int', '-25',
                          frame(first, 'field_b'), '1', frame(first, 'parent'), '1')
    assert text_cid(frame(changed_age, 'field')) == 'bafyreibwihomn7oyojaqcontrkrhi4isuyte237h34ep4pbec3o2e7utga'
    assert text_cid(frame(changed_age, 'parent')) == 'bafyreibprsiiqzu5lvcmkmtk7h2bdtycsyiglgmf6pkwrvuc6x5x6tmnf4'

    changed_name = execute(update, version, docid, 'name', 'string', 'Jane-é',
                           frame(first, 'field_a'), '1', frame(changed_age, 'parent'), '2')
    assert text_cid(frame(changed_name, 'field')) == 'bafyreic7jw62h5tmzmzhmhr3mjjy77ne4eu7mzlhhr7vbfrcvzkz32uuga'
    assert text_cid(frame(changed_name, 'parent')) == 'bafyreidbprhv6asxcyr2feturrnctjt7f2bxjope2re7jue6fe5upp7cdi'
    assert changed_age['docid'] == changed_name['docid'] == 'bae-03f1335f-0558-5c3d-8f5f-c688330cccc9'

if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
