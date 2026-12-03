# Run a checked Vive registry from the terminal

`defradb-words` reads one line at a time, executes it against a [word registry](../README.md) and flushes a reply. Each of its two collections can hold two rows, each with two unsigned decimal words. Selectors and handles belong to the registry. The process starts empty unless you open a journal.

## Build and write a row

Run from the Vive root using the [Core toolchain](../../../../core/README.md) and Clang. The build compiles the registry and session from Vive. Only the `stdio.vive` module receives the two scalar foreign functions for terminal I/O. [Build script](build.sh)

```sh
(cd core && lake build nativeC)
src=ports/defradb/bootstrap_collections/command_client
out=$(mktemp -d)
VIVE_STDLIB="$PWD/core/std" "$src/build.sh" core "$out"
"$out/defradb-words" <<'COMMANDS'
collection 0
insert 0 1 11 13
update 0 1 41 13
get 0 1 0
delete 0 1
get 0 1 0
COMMANDS
```

The writes return `ok`. The first read returns `value 41` and the second returns `refused` because the row was deleted. For an interactive session, launch `"$out/defradb-words"` and send EOF to close it.

| Command | Arguments |
| --- | --- |
| `collection` | Collection selector |
| `insert`, `update` | Collection, handle, first word, second word |
| `get` | Collection, handle, zero-based field position |
| `delete` | Collection, handle |
| `scan` | Collection, start handle, projected field |
| `scan-eq` | Collection, start handle, projected field, predicate field, expected word |

A malformed line or embedded NUL returns `invalid` and leaves the registry intact. A well-formed command that cannot be applied returns `refused`.

## Ordered reads

`scan` finds the first live handle at or after the start. `scan-eq` also requires a matching field value. A missing predicate field skips the row. To continue, start at the previous handle plus one. Exhaustion and an absent collection return `refused`. A hit returns `row HANDLE PRESENT VALUE`.

```sh
"$out/defradb-words" < "$src/scan-example.txt"
```

The first two scans return `row 0 1 0` for a stored zero and `row 0 0 0` for an absent field. The equality scan returns `row 1 1 29`. After update, delete and reuse, the last two reads return `row 0 1 83` and `row 0 1 71` from different collections. [Input session](scan-example.txt)

## Reopen a local word registry

Use the same `--journal PATH` across processes. In the build shell, write to a fresh journal and read it from a separate opener.

```sh
dir=$(mktemp -d)
printf 'collection 0\ninsert 0 1 1 29\nupdate 0 1 1 83\n' | "$out/defradb-words" --journal "$dir/words"
printf 'scan 0 0 1\n' | "$out/defradb-words" --journal "$dir/words"
```

The writer prints three `ok` replies and the opener prints `row 1 1 83`. The client replays accepted mutations before reading stdin. It appends and synchronizes each successful write before sending `ok`. Reads, refusals and malformed requests append nothing. A write can survive an interrupted reply.

The journal is a regular file. The client refuses a symlink at the final path component and holds an exclusive advisory lock until exit. Each opener verifies the locked inode at the given name and syncs its parent directory. For publication of a new file and recovery after an interrupted creation, see the [shared journal protocol](../../bootstrap_typed_client/README.md#publish-a-journal-file).

| Word journal component | Encoding |
| --- | --- |
| Header | 20 ASCII bytes, `VIVE-WORD-JOURNAL 1\n`, ending in a newline |
| Record | 40 bytes, five little-endian u64 words for operation, collection, handle and both fields |
| Operations | 1 create collection, 2 insert, 3 update, 4 delete. Unused words are zero. |
| Capacity | 4,096 mutations. A further accepted mutation ends the session before acknowledgement. |

Startup trims a partial last record only after validating the header and replaying all complete records. An unversioned file, malformed full record, refused history or oversized file stops the opener before stdin. The example above checks process restart. Power-loss recovery and DefraDB interchange require independent qualification.
