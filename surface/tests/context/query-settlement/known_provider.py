"""Run the independently specified real Core declaration query and cancellation cases."""
import contextlib
import ctypes
import errno
import importlib.util
import json
import os
from pathlib import Path
import select
import signal
import socket
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools import sealed_query

ORACLE = {'procedures': [{'name': 'main', 'params': [], 'keyParams': [], 'orderParams': [], 'formals': []}],
          'nominals': []}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def capture(module, selected, issuer):
    return module.SealedQuery.capture(
        issuer, expected_blob=selected['artifact_blob'], expected_bytes=selected['artifact_bytes'],
        build_record=Path(selected['build_record']).read_bytes(),
        expected_record_blob=selected['build_record_blob'])


def selection(source):
    path = Path(source)
    record = json.loads(path.read_text())
    record['build_record'] = path.parent / Path(record['build_record']).name
    return record


def reference(source):
    spec=importlib.util.spec_from_file_location('control_sealed_query', source)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def normal(module, selected, issuer, provider, dest):
    with capture(module, selected, issuer) as query:
        stdout, stderr, status = query._execute(str(provider), dest, module.MAX_STDOUT, module.MAX_STDERR, 6)
        (dest/'query.stdout').write_bytes(stdout)
        (dest/'query.stderr').write_bytes(stderr)
        (dest/'query.status').write_text(str(status)+'\n')
        actual=query.snapshot(provider, cwd=dest)
        expected=dict(version=1, entry=str(provider), sources=[[str(provider),provider.read_text()]], interface=ORACLE)
        require(actual == expected and json.loads(stdout) == expected, 'known provider interface or source changed')
        require(status == 0 and stderr == b'' and stdout.endswith(b'\n'), 'unexpected known-provider transport')
    return stdout


def absolute_deadline():
    return time.monotonic()+12


def await_reader(fifo, end):
    while time.monotonic() < end:
        try:
            return os.open(fifo,os.O_WRONLY|os.O_NONBLOCK|os.O_CLOEXEC)
        except OSError as error:
            if error.errno!=errno.ENXIO:
                raise
            time.sleep(0.002)
    raise TimeoutError('provider reader never opened')


def owned_status(fd):
    q=select.poll();q.register(fd,select.POLLIN)
    if not q.poll(10000):
        raise TimeoutError('owned process is still live')
    return os.waitid(os.P_PIDFD,fd,os.WEXITED)


def child_exc():
    import traceback
    traceback.print_exc()
    os._exit(94)


def leaf_identity(worker, dev, ino, fifo):
    # The live worker is our held child. The leaf is its only process child.
    ids=Path(f'/proc/{worker}/task/{worker}/children').read_text().split()
    require(len(ids)==1,'selected worker does not have exactly one query')
    pid=int(ids[0])
    fd=os.pidfd_open(pid)
    try:
        # No signal goes to this pid. Compare both kernel-established provenance and inodes
        # after pinning, while the worker and selected leaf are blocked at the FIFO.
        require(Path(f'/proc/{worker}/task/{worker}/children').read_text().split() == [str(pid)],
                'worker lost child ownership')
        require(os.getsid(pid)==pid and os.getsid(worker)==worker and pid!=worker,'query is not a separate session')
        stat=Path(f'/proc/{pid}/exe').stat()
        require((stat.st_dev,stat.st_ino)==(dev,ino),'query is not executing selected sealed ELF')
        # A successful nonblocking writer open can wake while the kernel is still
        # installing the reader's descriptor. Require the inode itself before killing.
        target = fifo.stat()
        end = absolute_deadline()
        while time.monotonic() < end:
            for entry in Path(f'/proc/{pid}/fd').iterdir():
                try:
                    observed = entry.stat()
                except FileNotFoundError:
                    continue
                if os.path.samestat(target, observed):
                    return pid, fd
            time.sleep(0.002)
        raise TimeoutError('selected leaf did not hold the gated provider')
    except BaseException:
        os.close(fd)
        raise


def cancellation(selected, issuer, fifo, dest):
    require(signal.getsignal(signal.SIGCHLD)==signal.SIG_DFL,'SIGCHLD state')
    libc=ctypes.CDLL(None,use_errno=True)
    if libc.prctl(36,ctypes.c_ulong(1),ctypes.c_ulong(0),ctypes.c_ulong(0),ctypes.c_ulong(0)):
        raise OSError(ctypes.get_errno(),'PR_SET_CHILD_SUBREAPER')
    os.mkfifo(fifo)
    rx,tx=socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
    rx.settimeout(8)
    with (dest/'worker.stdout').open('xb') as out,(dest/'worker.stderr').open('xb') as err:
        worker=os.fork()
        if worker==0:
            os.setsid();rx.close();os.dup2(out.fileno(),1);os.dup2(err.fileno(),2)
            signal.alarm(15)
            try:
                with capture(sealed_query,selected,issuer) as query:
                    st=os.fstat(query._fd)
                    tx.send(json.dumps([st.st_dev,st.st_ino]).encode());tx.close()
                    result=query.snapshot(fifo,cwd=dest,seconds=9)
                    print(result,flush=True)
                os._exit(93)
            except BaseException:
                child_exc()
        tx.close()
        with contextlib.ExitStack() as stack:
            stack.callback(rx.close)
            worker_fd=os.pidfd_open(worker)
            stack.callback(os.close,worker_fd)
            leaf_fd=None
            writer=None
            done=set()
            try:
                dev,ino=json.loads(rx.recv(128))
                writer=await_reader(fifo,absolute_deadline())
                os.write(writer,(HERE/'provider.vive').read_bytes().splitlines(keepends=True)[0])
                leaf,leaf_fd=leaf_identity(worker,dev,ino,fifo)
                stack.callback(os.close,leaf_fd)
                signal.pidfd_send_signal(worker_fd,signal.SIGKILL)
                w=owned_status(worker_fd);done.add('worker')
                q=owned_status(leaf_fd);done.add('query')
                events=dict(worker_pid=worker,query_pid=leaf,query_session=leaf,memfd_inode=ino,
                            worker_status=w.si_status,query_status=q.si_status,waiter_pid=os.getpid())
                (dest/'events.json').write_text(json.dumps(events,indent=2)+'\n')
                require(w.si_pid==worker and q.si_pid==leaf and all(x.si_code==os.CLD_KILLED and
                        x.si_status==signal.SIGKILL for x in [w,q]),'wrong owned wait')
                require(not (dest/'worker.stdout').read_bytes() and not (dest/'worker.stderr').read_bytes(),
                        'cancelled worker produced output')
            finally:
                first=sys.exception()
                problems=[]
                for name,fd in [('worker',worker_fd),('query',leaf_fd)]:
                    if fd is None or name in done:continue
                    try:
                        try:signal.pidfd_send_signal(fd,signal.SIGKILL)
                        except ProcessLookupError:pass
                        owned_status(fd)
                    except BaseException as exc:problems.append(exc)
                if writer is not None:
                    os.close(writer)
                # On failure before read-open the only possible orphan is our selected leaf.
                # Supply EOF if it is still opening this private FIFO, then wait/reap its
                # kernel-adopted identity; never signal a numeric PID from procfs.
                if first is not None:
                    until=absolute_deadline()
                    while time.monotonic()<until:
                        try:
                            adopted, _=os.waitpid(-1, os.WNOHANG)
                        except ChildProcessError:
                            break
                        if adopted:continue
                        try:
                            gate=os.open(fifo,os.O_WRONLY|os.O_NONBLOCK|os.O_CLOEXEC)
                        except OSError as error:
                            if error.errno!=errno.ENXIO:raise
                        else:
                            os.close(gate)
                        time.sleep(0.002)
                    else:
                        problems.append(RuntimeError('adopted query did not settle after FIFO EOF'))
                if problems:
                    if first is None:raise BaseExceptionGroup('cleanup',problems)
                    first.add_note('cleanup: '+repr(problems))
    # All descendants of this isolated single-case observer should have been reaped.
    try:
        unexpected=os.waitpid(-1,os.WNOHANG)
    except ChildProcessError:
        return
    raise RuntimeError(f'unsettled descendant: {unexpected}')


def main():
    issuer=Path(sys.argv[1]).resolve(strict=True)
    selected=selection(sys.argv[2])
    control=reference(sys.argv[3])
    out=Path(sys.argv[4]).resolve()
    out.mkdir()
    provider=(out/'provider.vive').resolve()
    provider.write_bytes((HERE/'provider.vive').read_bytes())
    for label in ('original','owned','cancel'):
        (out/label).mkdir()
    good=normal(control,selected,issuer,provider,out/'original')
    owned=normal(sealed_query,selected,issuer,provider,out/'owned')
    require(owned==good,'snapshot wire bytes changed')
    # Give the kernel cancellation case an isolated process/session and independent deadline.
    provider.unlink()
    flags = ['-O'] if sys.flags.optimize else []
    cancel = subprocess.run([sys.executable, '-I', '-S', '-B', *flags, __file__, 'cancel',
                             issuer, sys.argv[2], provider, out/'cancel'],
                            capture_output=True, timeout=30)
    (out/'cancel/observer.stdout').write_bytes(cancel.stdout)
    (out/'cancel/observer.stderr').write_bytes(cancel.stderr)
    (out/'cancel/observer.status').write_text(str(cancel.returncode)+'\n')
    require(cancel.returncode==0, f'cancellation observer failed: {cancel.stderr!r}')
    print('Known-provider complete snapshots and cancelled worker/query waits passed.')


if __name__=='__main__':
    if len(sys.argv) == 6 and sys.argv[1] == 'cancel':
        _, _, issuer, selected, provider, dest = sys.argv
        cancellation(selection(selected), Path(issuer), Path(provider), Path(dest))
    else:
        main()
