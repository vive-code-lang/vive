# A durable key-value server in Surface

This server accepts TCP requests on `127.0.0.1` and keeps its index in memory. Each successful change appends one record to a journal. Restarting the server with the same file rebuilds the index, including the revision of each value. Any local client can read, change or delete a key, or stop the server.

## Write a value and recover it

On Linux or macOS, install Python 3.11+, the [pinned Lean toolchain](../../core/README.md#try-it) and a system Clang. From the repository root, build the package compiler.

```sh
./dev build packageCore
```

Build `kv` in a fresh directory, then use the [study client](../../benchmarks/studies/durable_kv/correctness.py) to start two successive server processes. Each listens on a free port. The first writes `fruit` and stops. The second opens the same journal and reads `fruit`.

<!-- vive:run -->
```sh
demo=$(mktemp -d)
./vive build examples/durable-kv/service --bin kv -o "$demo/kv" > "$demo/build.json"
python3 - "$demo" <<'PY'
from pathlib import Path
import sys
from benchmarks.studies.durable_kv.correctness import GET, PUT, connect, exchange, request, service, stop

demo = Path(sys.argv[1])
for packet in [request(PUT, b"fruit", b"pear"), request(GET, b"fruit")]:
    with service(demo / "kv", demo / "kv.log", workers=4) as (server, port, _):
        with connect(port) as client:
            print(exchange(client, packet))
            stop(server, client)
PY
```

```text
(0, 1, b'')
(0, 1, b'pear')
```

The client prints `(status, revision, value)`. The PUT acknowledges revision 1 and the GET recovers the value at that revision. Run just the Python command again with the same `$demo` to see revision 2.

To serve the journal yourself, run `"$demo/kv" "$demo/kv.log" 0 4`. The arguments are the journal path, port and a positive worker count. Port 0 lets the OS choose a port. The server prints the bound port after it locks and replays the file. Each worker serves one connection at a time. Send a STOP request to shut it down.

## Talk to the server

Send an 8-byte request header followed by the key and value. In Python, the header is `struct.pack("<2sBBHH", b"VK", 1, op, len(key), len(value))`. Lengths count bytes. Keys are UTF-8, values are arbitrary bytes, and each field can hold up to 65,535 bytes.

| Operation | Code | Request body | Successful reply |
| --- | --- | --- | --- |
| GET | 1 | Key | Stored value and the revision of its last PUT |
| PUT | 2 | Key followed by value | New store revision |
| DELETE | 3 | Key | New store revision |
| STOP | 4 | Empty | Revision 0, followed by shutdown |

Read the 12-byte reply header as `struct.unpack("<HHQ", header)` to get the status, value length and revision. Then read exactly that many bytes. Status 0 means success. A GET or DELETE for a missing key returns status 1 and leaves the store revision in place. For a malformed header or invalid UTF-8, the server replies with status 2 and closes the connection. A store error triggers shutdown and a status 3 reply.

## Four packages

Follow a PUT through the [service manifest](service/vive.toml) and its dependencies.

```text
worker                  under the store lock                            worker
read and validate  →  update index → append record → sync → fill reply  →  send
```

1. The [service](service/server.vive) reads the request into a reusable worker buffer. [Wire](wire/wire.vive) validates the header and UTF-8 key. The sealed key and value borrow the packet. `using on fail key` releases the key if the value window cannot open. On success, the request takes the key and keeps the packet borrowed.
2. Under the lock, the [index](index/kv.vive) stores an owned row with the next revision. On a GET, the index lends the stored value to the caller, who copies it into the reply before releasing the lock.
3. The [journal](journal/journal.vive) writes the record and calls `fsync`. The resulting receipt borrows the exact store through its file. `acknowledge` consumes the receipt to put the revision in the reply. The checker rejects a second acknowledgement or a change of revision while the receipt is live.
4. The service releases the lock before sending the reply. A failed commit stops the service. If the connection drops after the sync, the mutation can persist even though the client missed the reply.

The index uses `..Query` in each operation to take a validated key and borrow its packet. The call `codec.key_bytes(packet, move key)?` consumes the validated key and returns bytes borrowed from the packet. `table.get_bytes` lends the stored row, while `table.remove_bytes` transfers it to the caller. In the service, `..SharedState` gives each worker the store handle and cancellation token as edited inputs.

If a launch or worker refuses, the `on fail` handler in `workers` requests cancellation. Once the workers rejoin, `listen` releases the shared handle and recovers the store before closing the listener.

The worker keeps its packet and response buffers in `using` bindings. It reuses them across requests and releases both when it exits. The journal's `open` procedure uses `using on fail table` because the index changes hands. If recovery fails, the procedure drops the index and closes the file. On success, it moves both into the new `Store`.

During replay, the journal checks each header against its bitwise inverse before trusting the lengths. It verifies the IEEE CRC32 and reapplies the mutation to the index. Recovery truncates an incomplete final record and refuses a complete corrupt record.

The [journal proof](../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement) connects the successful write and sync reports to the file passed to `acknowledge`. The manifest trusts the [OS](../../core/std/os.md#stream-ownership) and [synchronization](../../core/std/sync.md) providers. Physical persistence depends on the filesystem.

The [compiler tests](../../surface/tests/component/test_durable_kv.py) check invalid transfers and the native addresses of the borrowed PUT fields. The [application study](../../benchmarks/studies/durable_kv/README.md) exercises crash recovery, concurrent writes, injected sync failures and precompiled packages. It also compares the service with independent Rust and C++ implementations.
