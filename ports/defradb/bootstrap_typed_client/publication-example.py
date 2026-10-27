"""Run a real new-name sync failure, cold refusal, and successful named retry."""
import errno
import os
from pathlib import Path
import subprocess
import sys
import tempfile


client = Path(sys.argv[1]).resolve()
insert = bytes.fromhex('01 01 00 00 02 03 78')
batch = bytes([1, 12, 1, 1 + len(insert), 0]) + insert
body = bytes.fromhex('01 0f 00 01') + batch
wire = bytes([len(body)]) + body

with tempfile.TemporaryDirectory() as directory:
    journal = Path(directory) / 'store'
    args = [client, '--journal', journal]
    try:
        temporary = os.open(directory, os.O_TMPFILE | os.O_RDWR, 0o600)
    except OSError as error:
        if error.errno not in (errno.EOPNOTSUPP, errno.EISDIR, errno.EINVAL):
            raise
        first_published_sync = 2  # The expected inode is synced before the move.
    else:
        os.close(temporary)
        first_published_sync = 1
    for occurrence in (first_published_sync, 1):
        injected = ['strace', '-qq', '-o', str(Path(directory) / 'trace'),
                    '-e', f'inject=fsync:error=EIO:when={occurrence}', *args]
        refusal = subprocess.run(injected, input=wire, capture_output=True)
        assert refusal.returncode == 1 and not refusal.stdout
        assert b'sync journal directory' in refusal.stderr
        assert journal.read_bytes() == b'VIVE-TYPED-JOURNAL 2\n'
    accepted = subprocess.run(args, input=wire, capture_output=True, check=True)
    assert accepted.stdout == bytes.fromhex('04 00 00 00 01')
    saved = journal.read_bytes()
    repeated = subprocess.run(args, input=wire, capture_output=True, check=True)
    assert repeated.stdout == accepted.stdout and journal.read_bytes() == saved
    print('The named batch committed once after the directory sync succeeded.')
