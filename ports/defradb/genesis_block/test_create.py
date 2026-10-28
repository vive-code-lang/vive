"""Run the original database's mixed-scalar and CID-ordering examples."""
from pathlib import Path
import subprocess
import sys

def create(exe, version, fields):
    lines = subprocess.check_output([exe, version, *fields], text=True).splitlines()
    return {name: value for name, value in (line.split(' ', 1) for line in lines)}

def check(exe):
    users = 'bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq'
    result = create(exe, users, ['name', 'string', 'John', 'age', 'int', '27'])
    assert result['cid'] == 'bafyreietd4zrpryoigrbboqsdlca22rbu2pxgpqpjoxd4nsvlc6gs5guxa'
    assert result['docid'] == 'bae-03f1335f-0558-5c3d-8f5f-c688330cccc9'

    # The CID texts sort label before a. Their binary frames sort in reverse.
    schema = 'bafyreicok2xv4moocyeueajixsk2wyvzwylhtxpmivnajo2qkaxkciorfi'
    label, a = ['label', 'string', 'v34'], ['a', 'string', 'w0']
    forward = create(exe, schema, [*label, *a])
    reverse = create(exe, schema, [*a, *label])
    assert forward['field_a'] == reverse['field_b']
    assert forward['field_b'] == reverse['field_a']
    assert forward['parent'] == reverse['parent']
    assert forward['cid'] == 'bafyreieg4tdwxs2tidl3s457dqwp7n2bm35p2uoo5th7ud5xrkiz7o2bh4'
    assert forward['docid'] == 'bae-fc9ad921-c177-55e7-88d5-e139724ac5ee'

if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())
