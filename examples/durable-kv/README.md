# A durable key-value server in Surface

Start the server from the repository root on macOS or Linux. It prints the loopback port once it has locked and replayed the journal. Use port 0 to let the OS pick one.

```sh
./vive build examples/durable-kv/service --bin kv -o /tmp/kv
/tmp/kv /tmp/kv.log 7621 4
```

In a second terminal, write a value, read it back and stop the server.

```python
import socket
import struct

with socket.create_connection(("127.0.0.1", 7621)) as client, client.makefile("rb") as replies:
    for op, key, value in [(2, b"fruit", b"pear"), (1, b"fruit", b""), (4, b"", b"")]:
        client.sendall(struct.pack("<2sBBHH", b"VK", 1, op, len(key), len(value)) + key + value)
        status, count, revision = struct.unpack("<HHQ", replies.read(12))
        print(status, revision, replies.read(count))
```

Restart with the same file to recover the data. Omit the first request to read the saved revision.

## Four packages

- [Service](service/server.vive) owns the listener, workers, cancellation and shutdown. A worker keeps its own buffers and handles one connection at a time.
- [Wire](wire/wire.vive) checks the header and UTF-8 key. GET, PUT, DELETE and STOP have codes 1 to 4. Keys and values can each hold 65,535 bytes. A reply status of 0 means success, 1 means absent, 2 means malformed input and 3 means a server error.
- [Index](index/kv.vive) stores owned keys and records. Lookup borrows the query and lends the stored value to the caller without allocating. The worker copies the value once into its reply before releasing the lock.
- [Journal](journal/journal.vive) replays mutations and assigns revisions through the index. Each record includes the request, an inverted header and a CRC32. Recovery truncates a short tail and refuses a complete corrupt record.

One mutex protects the index through the journal write and `fsync`. Only then can another worker observe a mutation or the client receive success. Failure to commit stops the service. A disconnected client may have committed without receiving its reply.

This is a loopback example. Any client can stop the process. It accepts no remote connections and provides no authentication, compaction or multi-key transactions. The only trusted providers are [OS operations](../../core/std/os.vive) and [synchronization](../../core/std/sync.vive).

Run the [application study](../../benchmarks/studies/durable_kv/README.md) to compare independent Rust and Clang C++ implementations, test crash recovery and run against precompiled packages.
