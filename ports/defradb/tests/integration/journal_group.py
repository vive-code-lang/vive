"""Exercise the reply boundary with a paused or failing real journal sync on Linux."""
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bootstrap_typed_client'))
from natural_wire import frame, integer

ACK = frame(b'\0\0')
GET = frame(bytes([1, 2, 0, 0]))


def put(op, value):
    return frame(bytes([1, op, 0, 0]) + frame(integer(value)))


def read_value(value):
    return frame(b'\0\0' + integer(value))


def exercise(client, gate, store, fail):
    ordinary = [client, '--journal', store]
    assert subprocess.check_output(ordinary, input=put(1, 27)) == ACK
    event, notify = os.pipe()
    resume, command = os.pipe()
    env = dict(os.environ, LD_PRELOAD=str(gate), SYNC_EVENT=str(notify), SYNC_RESUME=str(resume))
    proc = subprocess.Popen([*ordinary, '--group-commit'], env=env, pass_fds=(notify, resume),
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)
    os.close(resume)
    os.close(notify)
    try:
        # The next request is incomplete. The previous replies must become
        # available without waiting for that request or for EOF.
        proc.stdin.write(put(7, -25) + put(7, 29) + GET[:1])
        assert select.select([event], [], [], 5)[0] and os.read(event, 1) == b'S'
        assert not select.select([proc.stdout], [], [], 0)[0]
        os.write(command, b'F' if fail else b'S')
        if fail:
            assert proc.wait(timeout=5) != 0 and proc.stdout.read() == b''
            return
        assert select.select([proc.stdout], [], [], 5)[0] and proc.stdout.read(2*len(ACK)) == ACK*2
        proc.stdin.write(GET[1:])
        assert select.select([proc.stdout], [], [], 5)[0] and proc.stdout.read(len(read_value(29))) == read_value(29)
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        os.close(event)
        os.close(command)
    assert subprocess.check_output(ordinary, input=GET) == read_value(29)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        gate = root/'gate.so'
        subprocess.run([os.environ.get('CC','cc'), '-shared', '-fPIC', '-o', gate,
                        Path(__file__).with_name('sync_gate.c')], check=True)
        journal = Path(__file__).resolve().parents[2] / 'bootstrap_journal'
        retry = root/'retry'
        subprocess.run([os.environ.get('CC','cc'), '-std=c11', '-I', journal,
                        Path(__file__).with_name('journal_retry.c'), journal/'records.c', '-o', retry], check=True)
        subprocess.run([retry, root/'retry.store'], check=True)
        for fail in (False, True):
            exercise(Path(sys.argv[1]).resolve(), gate, root/str(fail), fail)
