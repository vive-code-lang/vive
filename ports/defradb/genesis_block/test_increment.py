# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay a previously unset counter's first and second increments from an original Regolith history."""
from pathlib import Path
import subprocess
import sys


def run(exe, *args):
    return dict(line.split(' ', 1) for line in subprocess.check_output([exe, *map(str, args)], text=True).splitlines())


def frame(row, field):
    return row[field].split()[0]


def check(create, increment):
    version = 'bafyreiafakx3wvrn5qcnrc4blw4wtlbfe6js7ikcptff55wryfzxqcnlgm'
    initial = run(create, version, 'label', 'string', 'late')
    docid = 'bae-ad11f1ff-52bb-5e7d-b379-5a9c862329b9'
    assert initial['docid'] == docid
    first = run(increment, version, docid, 'hits', 3, -2745114185480267045,
                '-', 0, frame(initial, 'parent'), 1)
    assert frame(first, 'field') == '01711220d8b8297789929160c501ef8f291560bf0a8782374e10a7c6d4f2e19e4d2cbab2'
    assert frame(first, 'parent') == '017112203ece4b5427a48849e45dd254bd3cb88a0c423b2596bafde214a83b9d4683b8f1'
    second = run(increment, version, docid, 'hits', 3, 5495140612421921652,
                 frame(first, 'field'), 1, frame(first, 'parent'), 2)
    assert frame(second, 'field') == '01711220783617b9ac9d1ffc5c9583fdcaeb70ebfbcc30ebcacd6d53c36990ce21b41e4b'
    assert frame(second, 'parent') == '0171122031a6372814a33373ea4b88131388d4f5f04958954c20916e02d55473414d49d7'
    assert first['docid'] == second['docid'] == docid


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
