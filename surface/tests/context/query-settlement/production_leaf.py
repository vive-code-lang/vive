"""Read-only differential against the selected launcher, using the frozen benign ELF."""
import ctypes
import fcntl
import json
import os
from pathlib import Path
import select
import signal
import socket
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from surface.tools.sealed_query import _EXEC
sys.path.insert(0, str(HERE))
from check import require, sealed_elf, waitfd


def main(elf, out):
    out.mkdir()
    require(signal.getsignal(signal.SIGCHLD)==signal.SIG_DFL,'SIGCHLD disposition')
    libc=ctypes.CDLL(None,use_errno=True)
    if libc.prctl(36,ctypes.c_ulong(1),ctypes.c_ulong(0),ctypes.c_ulong(0),ctypes.c_ulong(0)):
        raise OSError(ctypes.get_errno(),'subreaper')
    fd=sealed_elf(elf)
    # A ready read (instead of a numeric process ID) must precede creator exit.
    rx,tx=socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
    rx.settimeout(8)
    for scenario,forecast in [('armed',-9),('parent-changed',75)]:
        prefix='good' if scenario=='armed' else 'wrong'
        with (out/(prefix+'.stdout')).open('xb') as stdout,(out/(prefix+'.stderr')).open('xb') as stderr:
            worker=os.fork()
            if worker==0:
                os.setsid();signal.alarm(12)
                owner=os.getpid()
                child=os.fork()
                if not child:
                    signal.alarm(12);os.setsid();rx.close()
                    # The probe's FD 3 is a control socket; move the ELF away from it first.
                    elf_fd=fcntl.fcntl(fd,fcntl.F_DUPFD_CLOEXEC,4);os.set_inheritable(elf_fd,True)
                    os.dup2(tx.fileno(),3,inheritable=True)
                    os.dup2(stdout.fileno(),1);os.dup2(stderr.fileno(),2)
                    os.execve(sys.executable,[sys.executable,'-I','-S','-B','-c',_EXEC,
                               str(owner if scenario=='armed' else -1),str(elf_fd),'cancel'],{'LC_ALL':'C','TZ':'UTC'})
                if scenario=='parent-changed':
                    os.waitid(os.P_PID, child, os.WEXITED|os.WNOWAIT)
                    os._exit(0)
                signal.pause();os._exit(95)
            wfd=os.pidfd_open(worker)
            lfd=None; waited=set()
            try:
                if scenario=='armed':
                    require(rx.recv(64)==b'ready 9','production exec did not preserve armed signal')
                    ids=Path(f'/proc/{worker}/task/{worker}/children').read_text().split()
                    require(len(ids)==1,'owned worker should have one child')
                    lfd=os.pidfd_open(int(ids[0]))
                    signal.pidfd_send_signal(wfd,signal.SIGKILL)
                wstatus=waitfd(wfd);waited.add('worker')
                if lfd is None:
                    # Kernel identifies this unreaped adopted child by waitid(P_ALL, WNOWAIT).
                    event=os.waitid(os.P_ALL,0,os.WEXITED|os.WNOWAIT)
                    lfd=os.pidfd_open(event.si_pid)
                status=waitfd(lfd);waited.add('leaf')
                require(wstatus==(-9 if scenario=='armed' else 0) and status==forecast,'production wait status')
            finally:
                for n,p in [('worker',wfd),('leaf',lfd)]:
                    if p is None:continue
                    try:
                        if n not in waited:
                            try:signal.pidfd_send_signal(p,signal.SIGKILL)
                            except ProcessLookupError:pass
                            waitfd(p)
                    finally:os.close(p)
            require((out/(prefix+'.stdout')).read_bytes()==(b'partial\n' if scenario=='armed' else b''),'stdout')
            require((out/(prefix+'.stderr')).read_bytes()==(b'query: begin\n' if scenario=='armed' else b'query: parent changed\n'),'stderr')
    print('Selected production launcher preserved SIGKILL across memfd exec and refused wrong parent.')


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
