# Run a checked Vive registry from the terminal

This terminal program exposes the bounded collection registry through a command protocol. Build it first, then use the examples below to send commands and inspect replies.

`defradb-words` keeps one in-memory registry alive while reading commands from standard input. The native emitter compiles the session, registry and document table from Vive. The C adapter reads a command and prints a response. Its two foreign functions receive only scalar words. The build grants those two functions to the local `stdio.vive` module. The database operations receive no foreign resources.

Build from the Vive repository root, with its `nativeC` executable already built.

```sh
out=$(mktemp -d)
ports/defradb/bootstrap_collections/command_client/build.sh core "$out"
"$out/defradb-words"
```

Each input line gets one flushed response. For example, enter the following lines.

```text
collection 0
collection 1
insert 0 0 11 13
insert 1 0 29 31
update 0 0 41 13
get 1 0 0
delete 1 0
get 1 0 0
insert 1 0 83 31
get 0 0 0
get 1 0 0
```

The four reads return `value 29`, `refused`, `value 41` and `value 83`. Successful collection creation and writes return `ok`. A request with the wrong syntax or an embedded NUL byte returns `invalid` and leaves the registry unchanged. End-of-file closes the registry.

| Command | Arguments |
| --- | --- |
| `collection` | collection selector |
| `insert`, `update` | collection selector, document handle, first word, second word |
| `delete` | collection selector, document handle |
| `get` | collection selector, document handle, zero-based field position |

Selectors and handles are local to this process. There are two collection slots and two document slots per collection. The sample input accepts two unsigned decimal word fields per document. Document IDs, GraphQL, disk persistence and the formal bootstrap interchange format have their own interfaces.

## Ordered reads

Use `scan COLLECTION START FIELD` to read the first live row at or after the inclusive local handle `START`. Use `scan-eq COLLECTION START FIELD MATCH_FIELD WORD` to require equality on another field, or on the projected field itself. Both return `row HANDLE PRESENT VALUE`. A present field has flag 1, including a stored zero. An absent projected field has flag 0 and value 0. An absent predicate field skips the row. To continue, start at the returned handle plus one. Exhaustion or an absent collection returns `refused`.

Run the [example session](scan-example.txt) through the built client.

```sh
"$out/defradb-words" < ports/defradb/bootstrap_collections/command_client/scan-example.txt
```

The first two scans read the same document. They return `row 0 1 0` for its stored zero and `row 0 0 0` for its missing field. The equality read returns `row 1 1 29`. After updating, deleting and reusing the lower handle, the final two reads return `row 0 1 83` from collection 0 and `row 0 1 71` from collection 1.

## Reopen a local word registry

Pass `--journal PATH` to keep accepted mutations in one private, versioned file. The supplied file must be a regular file. The client refuses a symbolic link at the final path component and holds an exclusive advisory lock until it exits. This example runs a writer and a separate opener against the same file.

```sh
dir=$(mktemp -d)
printf 'collection 0\ninsert 0 1 1 29\nupdate 0 1 1 83\n' | "$out/defradb-words" --journal "$dir/words"
printf 'scan 0 0 1\n' | "$out/defradb-words" --journal "$dir/words"
```

When the path is absent, the client publishes a complete, locked inode without replacing another creator. Linux filesystems with `O_TMPFILE` use a link from the open descriptor. On other filesystems the initializer records the expected inode in a directory attribute before moving the staged file. A cold reader checks this intent, including after a killed creator. A clean first open leaves one writable journal name. The shared protocol describes how a pending intent scopes recovery. [Journal publication](../../bootstrap_typed_client/README.md)

The writer prints three `ok` replies. The opener prints only `row 1 1 83`. Each open replays complete mutations through the same checked Vive session before consuming stdin. Reads, malformed requests and refused mutations leave the file unchanged. A successful mutation is appended and synchronized before the program attempts its `ok` reply. An abrupt exit can leave a complete accepted mutation whose terminal reply the caller never received.

Each durable opener checks that the name still identifies the locked file and syncs its containing directory before replay. A cold opener retries this step even when an earlier creator left a complete file at that name. The containing directory must be readable and support `fsync`.

A new journal starts with the 20 ASCII bytes `VIVE-WORD-JOURNAL 1\n`, where `\n` denotes one newline. Each 40-byte record stores the operation, collection selector, document handle, first field and second field as five little-endian unsigned 64-bit words. Operation codes 1, 2, 3 and 4 denote collection creation, insert, update and delete. Unused words are zero. The limit is 4,096 complete mutations. A further accepted mutation at the limit ends the session before printing a success reply.

On restart, fewer than 40 trailing bytes form an incomplete final record. The opener trims that suffix only after the header and every complete record have been accepted. It refuses an unversioned existing file, a malformed full record, a semantically refused history, or an oversized file. An error ends the session before reading terminal commands. The format covers process restarts with this word client. Formal DefraDB interchange and power-loss recovery have separate acceptance requirements.
