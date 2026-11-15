"""Exercise and settle the independent Linux parent/query histories in EXPECTED.json."""
import array
import ctypes
import fcntl
import json
import os
from pathlib import Path
import select
import signal
import socket
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import parent_exec

CREDS = struct.Struct('3i')


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def sealed_elf(path):
    fd = os.memfd_create('query-test', os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC)
    with open(path, 'rb') as src, open(fd, 'wb', closefd=False) as dst:
        dst.write(src.read())
    fcntl.fcntl(fd, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_SHRINK |
               fcntl.F_SEAL_GROW | fcntl.F_SEAL_SEAL)
    readonly = os.open(f'/proc/self/fd/{fd}', os.O_RDONLY | os.O_CLOEXEC)
    os.close(fd)
    return readonly


def leaf(case, expected_parent, fd, sock):
    os.setsid()
    os.dup2(sock.fileno(), 3, inheritable=True)
    sock = socket.socket(fileno=3) if sock.fileno() != 3 else sock
    own = os.pidfd_open(os.getpid())
    sock.sendmsg([b'launcher'], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, array.array('i', [own]))])
    os.close(own)
    require(sock.recv(1) == b'a', 'no arm authorization')
    if case != 'unarmed':
        parent_exec.arm(-1 if case == 'wrong-parent' else expected_parent)
    parent_exec.exec_query(fd, case)


def worker(case, fd, sock, out, err):
    os.setsid()
    creator = os.getpid()
    child = os.fork()
    if child == 0:
        signal.alarm(12)
        os.dup2(out, 1)
        os.dup2(err, 2)
        leaf(case, creator, fd, sock)
    signal.alarm(12)
    sock.close()
    os.close(out)
    os.close(err)
    # Observe, do not reap. Our subreaper will wait the adopted query itself.
    os.waitid(os.P_PID, child, os.WEXITED | os.WNOWAIT)
    os._exit(0)


def receive(sock):
    body, fields, flags, _ = sock.recvmsg(64, socket.CMSG_SPACE(4) + socket.CMSG_SPACE(CREDS.size))
    require(not flags & socket.MSG_CTRUNC, 'truncated sender identity')
    data = {kind: value for level, kind, value in fields if level == socket.SOL_SOCKET}
    pid = CREDS.unpack(data[socket.SCM_CREDENTIALS])[0]
    fd = struct.unpack('i', data[socket.SCM_RIGHTS])[0] if socket.SCM_RIGHTS in data else None
    return body.decode(), pid, fd


def waitfd(fd):
    ready = select.poll()
    ready.register(fd, select.POLLIN)
    require(ready.poll(8000), 'owned process deadline')
    stat = os.waitid(os.P_PIDFD, fd, os.WEXITED)
    return stat.si_status if stat.si_code == os.CLD_EXITED else -stat.si_status


def trial(case, elf, area):
    require(signal.getsignal(signal.SIGCHLD) == signal.SIG_DFL, 'SIGCHLD disposition')
    # This command runs as its own single-threaded observer, never in test discovery.
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, ctypes.c_ulong(1), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)):
        raise OSError(ctypes.get_errno(), 'PR_SET_CHILD_SUBREAPER')
    fd = sealed_elf(elf)
    recv, tx = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
    recv.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
    recv.settimeout(8)
    with (area/'stdout').open('xb') as out, (area/'stderr').open('xb') as err:
        pid = os.fork()
        if not pid:
            try:
                recv.close()
                worker(case, fd, tx, out.fileno(), err.fileno())
            except BaseException as e:
                os.write(2, (str(e)+'\n').encode())
            os._exit(95)
        wfd = os.pidfd_open(pid)
        tx.close()
        os.close(fd)
        leaf_fd = None
        status = {}
        try:
            msg, leaf_pid, leaf_fd = receive(recv)
            require(msg == 'launcher' and leaf_fd is not None, 'launcher identity')
            reported_pid = next(line for line in Path(f'/proc/self/fdinfo/{leaf_fd}').read_text().splitlines()
                                if line.startswith('Pid:')).split()[1]
            require(int(reported_pid) == leaf_pid and os.getsid(leaf_pid) == leaf_pid, 'separate query identity')
            require(os.getsid(pid) == pid and pid != leaf_pid, 'separate worker identity')
            expected_ready = None
            cause = None
            if case == 'death-before-arm':
                signal.pidfd_send_signal(wfd, signal.SIGKILL)
                status['worker'] = waitfd(wfd)
            recv.send(b'a')
            if case not in ('wrong-parent','death-before-arm'):
                expected_ready, who, more = receive(recv)
                require(who == leaf_pid and more is None, 'memfd exec identity')
                if case == 'normal':
                    recv.send(b'g')
                else:
                    sel = select.poll()
                    sel.register(wfd, select.POLLIN)
                    if case == 'timeout':
                        try:
                            if not sel.poll(20):
                                raise TimeoutError()
                        except TimeoutError as exc:
                            cause = type(exc).__name__
                    elif case == 'interruption':
                        # Deliver SIGINT to this isolated controller while the worker waits.
                        signal.signal(signal.SIGALRM, lambda *_: signal.raise_signal(signal.SIGINT))
                        try:
                            signal.setitimer(signal.ITIMER_REAL, 0.02)
                            sel.poll(8000)
                        except KeyboardInterrupt as exc:
                            cause = type(exc).__name__
                        finally:
                            signal.setitimer(signal.ITIMER_REAL, 0)
                    signal.pidfd_send_signal(wfd, signal.SIGKILL)
                    status['worker'] = waitfd(wfd)
                    if case == 'unarmed':
                        recv.send(b'g')
            if 'worker' not in status:
                status['worker'] = waitfd(wfd)
            status['leaf'] = waitfd(leaf_fd)
            # No second content or ready packet can be hidden behind socket/child exit.
            require(recv.recv(64) == b'', 'unexpected extra query event')
        finally:
            first = sys.exception()
            cleanup = []
            for name, bound in [('worker', wfd), ('leaf', leaf_fd)]:
                if bound is None:
                    continue
                try:
                    if name not in status:
                        try:
                            signal.pidfd_send_signal(bound, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        waitfd(bound)
                except BaseException as exc:
                    cleanup.append(exc)
                finally:
                    os.close(bound)
            recv.close()
            # A launcher that failed before passing its pidfd remains an adopted child.
            # Each actor armed its own fallback. Wait only for this observer's children.
            while True:
                try:
                    os.waitpid(-1, 0)
                except ChildProcessError:
                    break
            if cleanup:
                if first is None:
                    raise BaseExceptionGroup('cleanup', cleanup)
                first.add_note('cleanup: ' + repr(cleanup))
    return [status['worker'], status['leaf'], (area/'stdout').read_text(),
            (area/'stderr').read_text(), expected_ready, cause]


def main():
    if len(sys.argv) == 5 and sys.argv[1] == 'actor':
        case, elf, dest = sys.argv[2:]
        root = Path(dest)
        actual = trial(case, elf, root)
        (root/'actual.json').write_text(json.dumps(actual, indent=2)+'\n')
        expected = json.loads((HERE/'EXPECTED.json').read_text())[case]
        require(actual == expected, f'{case}: {actual} != {expected}')
        return
    root = Path(sys.argv[1]).resolve()
    root.mkdir()
    elf = root/'probe'
    subprocess.run(['cc','-std=c11','-O2','-Wall','-o',elf,HERE/'probe.c'],check=True)
    results = {}
    for case in json.loads((HERE/'EXPECTED.json').read_text()):
        dest = root/case
        dest.mkdir()
        actor = subprocess.run([sys.executable,'-I','-S','-B',__file__,'actor',case,elf,dest],
                               capture_output=True,timeout=30)
        (dest/'controller.stdout').write_bytes(actor.stdout)
        (dest/'controller.stderr').write_bytes(actor.stderr)
        results[case] = actor.returncode
        (root/'status.json').write_text(json.dumps(results,indent=2)+'\n')
        require(actor.returncode == 0, f'{case} exited {actor.returncode}: {actor.stderr!r}')
    print(f'{len(results)} Linux query settlement cases passed')


if __name__ == '__main__':
    main()
