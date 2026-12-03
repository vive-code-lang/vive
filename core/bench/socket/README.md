# Linux stream socket probe

Use the echo replay to compare a Linux stream with the checked model one scheduler turn at a time. Use the [syscall probe](#independent-linux-syscall-fixtures) to observe a short send, an interrupted read or descriptor reuse directly. For a client that talks to a running server, see the [durable key-value example](../../../examples/durable-kv/README.md).

Run both checks from `core/` on Linux. The echo replay needs Python 3 and the [pinned Lean toolchain](../../README.md#try-it).

```sh
lake build Vive.Socket
lake env lean --run bench/socket/Emit.lean > /tmp/vive-socket-image.json
python3 bench/socket/run_image.py /tmp/vive-socket-image.json
```

The exporter runs the source checker, erases the annotations, and emits the
actual instruction tables and scheduler turns. The Python adapter executes
those tables against a fresh nonblocking Linux socketpair. On every turn it
compares the active procedures and program counters or returned branches,
bytes sent and received in each direction, write-half flags, and close counts
with the corresponding Lean `Language.step`.

| Source run | Matched prefixes | Outcome | Forward bytes received | Reverse bytes received | FD close counts |
| --- | ---: | --- | --- | --- | --- |
| Echo | 54 | Success | 11, 29 | 11, 29 | 1, 1 |
| Truncated frame | 49 | Failure | 11 | Empty | 1, 1 |
| Canceled receive | 52 | Failure | Empty | Empty | 1, 1 |

The canceled turn takes the cooperative error continuation before calling
`recv`. The following sender call returns a real `EPIPE`. A one-byte send
request deliberately reproduces the selected short-transfer schedule. The
model accepts an arbitrary positive prefix of a request. The independent C
fixture below tests a large request that the kernel actually shortens.

The Lean theorem starts after successful `socketpair`. It checks exclusive
descriptor access, stream ordering and close obligations for any finite
schedule. It gives no completion deadline. This model has two fixed
descriptors and no duplicating, inheriting or passing descriptors across an
FFI. It checks FD lifetime statically and reports a send on an already
shut-down local write half through the broken-pipe branch. The adapter
supplies syscall results. The three replays test that boundary and do not
prove the Linux kernel or the Python implementation.

## Independent Linux syscall fixtures

From `core/`, compile the [C probe](probe.c) with pthread support. The observer reads Linux procfs to check that the receiving thread is inside the system call before sending a signal.

```sh
cc -O2 -pthread bench/socket/probe.c -o /tmp/vive-socket-probe
timeout 10s /tmp/vive-socket-probe
```

On x86-64 Linux 6.2.0-1019-azure with GCC 13.3.0, 32 independent executions
reported the same six outcomes.

```text
stream payload=11,29 first_recv=1/8 eof=0 reverse=2/2 close=1,1 stale=EBADF
truncated payload=11 waitall=1/2 eof=0 close=1,1 stale=EBADF
cancel peer_closed_before_send result=EPIPE close=1,1 stale=EBADF
partial_send sndbuf=8192 sent=8064/65536 delivered=8064 close=1,1 stale=EBADF
interrupt observed_syscall=read result=EINTR recovered=11,29 close=1,1 stale=EBADF
reuse same_fd=yes stale_send=99 new_peer=99 original_peer=EOF old_close=1,1 new_close=1,1
```

The frame sender requests one byte per call. The first receive requests eight
bytes while only `11` is available, so its one-byte return is a real short read.
The second byte, `29`, arrives before write-half shutdown. The peer drains it,
observes EOF and sends the frame back in the other direction. In the truncated
case, the peer asks for both bytes with `MSG_WAITALL` and receives only `11`
before EOF.

The large nonblocking send requests all 65,536 bytes in one call with a bounded
socket buffer. The receiver compares every returned byte with the requested
prefix. The positive short-send count depends on the kernel. The cancelled case
closes the peer before sending with `MSG_NOSIGNAL`, the default `SIGPIPE`
disposition and the signal unblocked.

For `EINTR`, a helper waits until procfs reports the reader inside the actual
`read` syscall on the empty socket. It then delivers `SIGUSR1` specifically to
that thread with restart disabled. The reader observes `EINTR` and later reads
the complete frame on the same descriptor. Each case counts successful closes
by original descriptor. A stale receive immediately following each close
returned `EBADF`. The probe covers local stream descriptors and Linux syscall
outcomes.

The reuse case creates a second socketpair immediately after closing one
original endpoint. Linux assigns the released integer to a new socket. An
unchecked `send` through the stale integer succeeds and delivers byte `99` to
the new peer. The original peer sees EOF. Each of the four socket lifetimes
records one successful close. This native case exercises descriptor reuse
outside the Lean model's fixed pair. The source checker rejects the stale use
when ownership of the original endpoint ends.
