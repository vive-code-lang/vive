# Files, TCP and processes

Select the library in a [package](../design/packages.md). The final host supplies the grant even when a dependency makes the calls.

```toml
[package]
name = "example"
version = "1"

[dependencies]
std = { modules = ["os"] }

[native]
trust = ["std@1/os.vive"]

[bin]
example = "main"
```

The following program writes its first argument to standard output. Run it with `./vive run DIR -- "hello world"`.

```text
places: word

fn main()
  let out:Stream, text:buffer<u8>
  invoke os_arg 1 text err ?
  invoke os_stdout out err else failed
  invoke os_write_all out text err else close
  drop text
  invoke os_close out err ?
  return
  close:
  invoke os_close out ignored -> failed, failed
  failed:
  drop text
  fail
```

The checked [library](os.vive) owns the resources and implements full transfers, timeout budgets, argument construction and directory synchronization. The [C adapter](../runtime/os.c) makes POSIX calls on Linux and macOS. It borrows byte views only for the duration of each call. The adapter, OS and native compiler are trusted. Reference does not simulate these host effects.

## Stream ownership

Files, sockets and listeners share a `Stream` resource. It can move to another worker. Use `os_close` exactly once per acquired handle. Close consumes the handle even if the OS reports a delayed error. Retrying a close could affect another worker that reused the same descriptor number. All other stream operations retain the handle on both exits.

In the tables, the operands come first, followed by the success outputs. Every operation also takes a vacant final word for the platform's errno on refusal unless indicated otherwise. Write `invoke os_open path 1 io err ?`, for example. Inputs such as paths, payloads and arguments are bytes. They need no terminator and may be empty where the OS allows it. Embedded NUL in a path refuses.

| Operation | Behavior |
| --- | --- |
| `os_open path mode → io` | Modes 0–5 select read only, read/write and create, read/write and truncate or create, exclusive create, append or create, and read-only directory. Creation respects the process umask. |
| `os_stdin`, `os_stdout`, `os_stderr → io` | Duplicate the standard stream. Closing this handle preserves the original. |
| `os_dup io → other` | Duplicate a descriptor. The two handles share the file offset, flags and advisory lock. |
| `os_read io dst → size`, `os_write io src → size` | One transfer, retrying interruption. For a nonempty destination, zero bytes read means EOF. |
| `os_read_full io dst → size` | Fill the destination or stop at EOF. A short size is a successful partial read. |
| `os_write_all io src` | Finish partial writes. Refusal can leave an already-written prefix. |
| `os_write_pending file src → written` | Write the full payload through a `ref<Stream>`. Only success yields a `Written@file`. Refusal can leave a prefix. |
| `os_sync_written file written → receipt` | Consume `Written@file` on either exit. Only a successful `fsync` yields a `SyncedWrite@file`. |
| `os_read_at`, `os_read_full_at`, `os_write_all_at` | Add `first count` after the view to select a checked subrange. These positions index memory. They do not seek the file. |
| `os_wait_readable io millis → ready` | Return 0 on timeout and 1 on readiness, including EOF. Readiness does not reserve bytes against a second reader. |
| `os_seek io offset origin → position` | Interpret offset as a signed 64-bit displacement. Origins 0, 1 and 2 denote start, current position and end. |
| `os_lock io` | Try a nonblocking exclusive advisory lock. Closing the last duplicate releases it. |
| `os_truncate io size`, `os_sync io` | Set file length or call `fsync`. |
| `os_sync_parent path` | Open and sync the containing directory, then close it. Useful after creating or renaming a file. |
| `os_stat path → kind size` | Follow symbolic links. Kind is 1 for a regular file, 2 for a directory, 0 otherwise. |
| `os_mkdir path`, `os_rmdir path`, `os_unlink path`, `os_rename from to` | Change directory entries. |

Only the OS module can construct these two proofs of completion. Both retain the exact stream view and can be consumed once or dropped. The [journal](../../examples/durable-kv/journal/journal.vive) wraps the sync proof in a receipt that also keeps the store's current revision fixed until acknowledgement. The OS determines what a successful sync guarantees on the selected filesystem.

The separate [path library](path.vive) needs no grant. `path_split path → first count` locates the final component after excluding trailing separators. The preceding prefix names the parent. An empty prefix means the working directory. `path_join left right dst → size` joins paths, respecting an absolute right operand. Neither operation resolves symbolic links.

## Sockets

| Operation | Behavior |
| --- | --- |
| `os_listen address port → io` | Create a TCP listener. IPv4 addresses are words in host order. Use `0x7f000001` for loopback. Port 0 asks the OS to select a free port. |
| `os_connect address port → io` | Connect a blocking IPv4 TCP stream. |
| `os_port io → port` | Read the local port. |
| `os_accept io → client` | Wait for a blocking client stream. |
| `os_accept_timeout io millis → client` | Refuse on timeout. Check with `os_timed_out`. |
| `os_shutdown io` | Disable both directions on a socket. Its handles still require close. |

A listener is nonblocking internally. If another worker accepts the connection first, the operation retries within the original monotonic timeout. A timeout of zero polls once. The all-ones word waits indefinitely. Socket writes suppress SIGPIPE. Programs linked with the OS adapter also ignore SIGPIPE from pipes and report write failures to the caller.

## Arguments, process and clock

| Operation | Behavior |
| --- | --- |
| `os_argc → count` | Count arguments, including the program name. Takes no errno output. |
| `os_arg index → data` | Copy one argument into a fresh `buffer<u8>`. |
| `os_arg_size index → size`, `os_arg_copy index dst` | Use caller storage instead. A short destination refuses. |
| `os_argument dst at src → next` | Append one argument and its NUL terminator. Refuse on an embedded NUL or short destination. Takes no errno output. |
| `os_spawn path args → child` | Invoke a program with inherited environment and standard streams. Search PATH for a name without a slash. The path supplies argv[0]. The additional arguments are concatenated NUL-terminated byte strings. An empty view supplies none. |
| `os_terminate child` | Send SIGTERM. The child still requires a wait. |
| `os_wait_child child → code signal` | Consume the `Process` resource and reap the child. A nonzero signal means it terminated by signal. Otherwise code is its exit status. |
| `os_pid → id` | Current process ID. Takes no errno output. |
| `os_now → nanos`, `os_monotonic → nanos` | Unix time and monotonic time in nanoseconds respectively. |
| `os_sleep nanos` | Sleep, resuming after interruption. |

`os_error_message code dst → size` writes the host error text and a trailing NUL. Size excludes the NUL. `os_error_kind code → kind` and `os_timed_out code → yes` need no errno output. Kinds 1–10 mean interrupted, timed out, missing, already exists, permission denied, would block, broken connection, invalid argument, out of memory and out of space. Kind 0 covers other platform errors. Keep the original code for diagnostics.
