# Files, TCP and processes

The OS library gives a native Vive program access to files, TCP sockets, process arguments, child processes and clocks on Linux and macOS. The checker tracks who must close each stream or wait for each child. The native compiler, POSIX adapter and OS carry out the host effects. Use a native program or test to exercise them. [Library source](os.vive) · [POSIX adapter](../runtime/os.c)

## Write an argument to standard output

With the [package tools built](../design/packages.md), create a directory for the program. Save this manifest as `vive.toml` there. The dependency supplies the declarations. The `trust` entry authorizes the native provider. The final host supplies this grant even when a dependency makes the calls.

```toml
[package]
language = "1"
name = "example"
version = "1"

[dependencies]
std = { modules = ["os"] }

[native]
trust = ["std@1/os.vive"]

[bin]
example = "main"
```

Save this source as `lib.vive` beside the manifest.

<!-- vive:check -->
```vive
import std.os (os_arg, os_stdout, os_write_all, os_close)

pub fn main()
  using text := os_arg(1)
  out := os_stdout()
  scope
    on fail invoke os_close(out, _) either
    os_write_all(edit out, text)
  os_close(move out)
```

From the repository root, replace `DIR` with the program directory and run the package.

```sh
./vive run DIR -- "hello world"
```

The program writes the eleven bytes of `hello world` and exits zero. Argument 0 is the executable name. With no argument 1, `os_arg` refuses before the program acquires the stream. If the write fails, the handler inside `scope` closes `out` and the program refuses. After a successful write, execution leaves the scope before closing `out`. A failed close consumes the stream, so this program never retries it. `using` releases the argument buffer on every exit.

## Stream ownership

Files, sockets and listeners share the mobile `Stream` resource. Transfer a stream to another worker or close it once. `os_close` consumes the handle on either exit, including when the OS reports a delayed error. Another worker may already have reused the descriptor number. Operations that edit the stream leave it with the caller on both exits. `os_dup` creates a second handle with its own close obligation.

The tables show inputs followed by success outputs. Unless specified, `invoke` takes a vacant final word for the platform's errno on refusal, as in `invoke os_open path 1 io err ?`. Use `_` to ignore that word. In the example, `either` continues after either close outcome so the write refusal still reaches the caller. Paths and individual arguments are byte views without a terminator. A path with an embedded NUL refuses. The adapter borrows each view for the duration of the call.

### Open and position a file

| `os_open path mode → io` | Access |
| --- | --- |
| 0 | Read an existing file. |
| 1 | Read and write, creating the file if needed. |
| 2 | Read and write, truncating an existing file or creating a new one. |
| 3 | Create a new file for reading and writing. Refuse if the path exists. |
| 4 | Write in append mode, creating the file if needed. |
| 5 | Open a directory for reading. |

Creation respects the process umask.

| Operation | Behavior |
| --- | --- |
| `os_stdin`, `os_stdout`, `os_stderr → io` | Duplicate the standard stream. Closing the duplicate preserves the original. |
| `os_dup io → other` | Duplicate a descriptor. The two handles share the file offset, flags and advisory lock. |
| `os_seek io offset origin → position` | Move by a signed 64-bit displacement from the start (0), current position (1) or end (2). |
| `os_lock io` | Try a nonblocking exclusive advisory lock. Closing the last duplicate releases it. |
| `os_truncate io size` | Set the file length. |
| `os_stat path → kind size` | Follow symbolic links. Kind is 1 for a regular file, 2 for a directory and 0 otherwise. |
| `os_mkdir path`, `os_rmdir path`, `os_unlink path`, `os_rename from to` | Change directory entries. |

The [path library](path.vive) works on bytes without a native grant or symbolic link resolution. `path_split path → first count` finds the last component after excluding trailing separators. An empty parent prefix denotes the working directory. `path_join(left, right, dst)` returns the length written to `dst:mutbytes`. An absolute `right` replaces `left`. A short destination stays unchanged.

### Read or write bytes

Pass `edit io` for the stream and ordinary values for views, offsets and timeouts. For example, `os_seek(edit io, 0, 0)` rewinds a file and `os_read_full(edit io, dst)` fills the mutable view or stops at EOF. Use `invoke` with the final error slot to retain the errno.

| Operation | Behavior |
| --- | --- |
| `os_read io dst → size`, `os_write io src → size` | One transfer, retrying interruption. A successful transfer can be short. For a nonempty destination, zero bytes read means EOF. |
| `os_read_full io dst → size` | Fill the destination or stop at EOF. A short size is a successful partial read. A later error can leave a prefix in `dst`. |
| `os_write_all io src` | Write the remaining suffix after each short transfer. An empty payload needs no write. If a transfer fails or reports zero bytes, refuse. An earlier prefix can remain visible. |
| `os_read_at io dst first count → size`, `os_read_full_at io dst first count → size`, `os_write_all_at io src first count` | Select a checked subrange of the memory view. Use `os_seek` to set the file position. |
| `os_wait_readable io millis → ready` | Return 0 on timeout and 1 on readiness, including EOF. Another reader can still consume the bytes before the next read. |

### Acknowledge a synchronized write

Use `os_sync io` to call `fsync` and `os_sync_parent path` to open, sync and close the containing directory after creating or renaming a file. If both sync and close refuse, `os_sync_parent` returns the sync error. When a caller must present evidence of a completed write to the same file, use a borrowed `file:ref<Stream>` in both steps.

| Step | Success | Refusal |
| --- | --- | --- |
| `os_write_pending file src → written` | Wrote the whole payload and issued `Written@file`. | A prefix may have been written. |
| `os_sync_written file written → receipt` | Consumed `written`, completed `fsync` and issued `SyncedWrite@file`. | Consumed `written`. The caller has no receipt. |

Only the OS module can issue these two values. Each keeps the exact stream borrowed until consumed or dropped. The journal wraps the sync receipt in a receipt that also keeps the store revision fixed through acknowledgement. The filesystem and OS determine the durability of a successful sync. [Journal implementation](../../examples/durable-kv/journal/journal.vive)

## Sockets

| Operation | Behavior |
| --- | --- |
| `os_listen address port → io` | Create a TCP listener. IPv4 addresses are words in host order. Use `0x7f000001` for loopback. Port 0 asks the OS to select a free port. |
| `os_connect address port → io` | Connect a blocking IPv4 TCP stream. |
| `os_port io → port` | Read the local port. |
| `os_accept io → client` | Wait for a blocking client stream. |
| `os_accept_timeout io millis → client` | Refuse on timeout. Inspect the errno with `os_timed_out`. |
| `os_shutdown io` | Disable both directions on a socket. Each handle still requires close. |

The listener is nonblocking internally. If another worker accepts the connection first, the operation retries within the original monotonic timeout. Zero polls once and `0xffffffffffffffff` waits indefinitely. Socket writes suppress SIGPIPE. Native programs that initialize the OS adapter also ignore SIGPIPE from pipes, so the caller receives a write failure.

## Arguments, process and clock

| Operation | Behavior |
| --- | --- |
| `os_argc → count` | Count arguments, including the program name. Takes no errno output. |
| `os_arg index → data` | Copy one argument into a fresh `buffer<u8>`. |
| `os_arg_size index → size`, `os_arg_copy index dst` | Use caller storage. A short destination refuses. |
| `os_argument(dst, at, src)` | Append one argument and its NUL terminator, returning the next offset. An embedded NUL or a short destination leaves all bytes unchanged. Takes no errno output. |
| `os_spawn path args → child` | Invoke a program with inherited environment and standard streams. Search PATH for a name without a slash. The path supplies argv[0]. Pass additional arguments as concatenated NUL-terminated strings. An empty view supplies none. |
| `os_terminate child` | Send SIGTERM. The caller still owns the child on both exits. |
| `os_wait_child child → code signal` | Consume the process on either exit. On success a nonzero signal means the process terminated by signal. Otherwise `code` is its exit status. |
| `os_pid → id` | Current process ID. Takes no errno output. |
| `os_now → nanos`, `os_monotonic → nanos` | Use Unix time for timestamps and monotonic time for elapsed intervals. Both return nanoseconds. |
| `os_sleep nanos` | Sleep, resuming after interruption. |

## Diagnose a refusal

Keep the original errno for diagnostics. `os_error_message code dst → size` writes the host message and a trailing NUL. `size` excludes the NUL. `os_error_kind code → kind` and `os_timed_out code → yes:bool` take no errno output. Use `if os_timed_out(code)` to handle a timeout.

| Kind | Meaning | Kind | Meaning |
| --- | --- | --- | --- |
| 1 | Interrupted | 6 | Would block |
| 2 | Timed out | 7 | Broken connection |
| 3 | Missing | 8 | Invalid argument |
| 4 | Already exists | 9 | Out of memory |
| 5 | Permission denied | 10 | Out of space |

Kind 0 covers other platform errors. The platform fixture exercises lock refusal, a timed accept, a loopback transfer, and child exit and termination. Its driver checks that the resulting file contains `data`. [Native tests](../tests/integration/packages/platform/lib.vive) · [Package test driver](../tests/integration/packages/native_applications.py)
