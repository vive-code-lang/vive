# Run the local DefraDB document service

This is a bounded local document service, not the full DefraDB server. Build it, start it with a fresh directory, then use the Go client or the Python examples below to exercise the supported routes.

## Build and start

On Linux, build from the repository root with Lake and a C compiler. The service listens on IPv4 loopback. A new data directory starts with no collections.

```sh
work=$(mktemp -d)
(cd core && lake build nativeC)
ports/defradb/natural_rest_server/build.sh "$PWD/core" "$work/build"
mkdir "$work/database"
"$work/build/natural-rest-server" --directory "$work/database" 0
```

## Create a collection and document

The service prints its loopback address. In a second shell, replace `PORT` below with the printed port and use the stock Go `defradb` client to register one collection and write a document. John’s returned DocID is stable for this schema and these values.

```sh
client_root=$(mktemp -d)
addr=127.0.0.1:PORT
doccli() { defradb --rootdir "$client_root" --url "$addr" client "$@"; }
doccli collection add 'type Users { name: String age: Int }'
doccli document add --collection-name Users '{"name":"John","age":27}'
doc=bae-03f1335f-0558-5c3d-8f5f-c688330cccc9
doccli document get --collection-name Users "$doc"
doccli query "{person: Users(docID: \"$doc\") { id: _docID name age }}"
doccli document update --collection-name Users --docID "$doc" --updater '{"age":-25}'
doccli document delete --collection-name Users --docID "$doc"
doccli document get --collection-name Users --show-deleted "$doc"
```

Stop the service with Ctrl-C and run the same launch command to reopen the directory. Set `addr` to its newly printed host and port before reading the saved document. Each collection has a `schema.graphql` and a `documents.store`. A successful group is published in one directory rename and reopens with its original schema and documents. To start with a fixed schema instead, use `natural-rest-server SDL_FILE STORE TYPED_CLIENT PORT`.

The directory example registers Flags, then submits Users and Flags in one command. The existing Flags declaration makes the request fail and leaves Users unregistered. A retry registers Users and People together and returns their metadata in declaration order. The example writes to both collections, verifies them after restart and updates a saved Boolean. Run these examples from the build shell. [Directory example](directory_example.py) · [Configured document and error example](example.py)

```sh
python3 -B ports/defradb/natural_rest_server/directory_example.py "$work/build" "$(command -v defradb)"
python3 -B ports/defradb/natural_rest_server/example.py "$work/build"
```

The stock `collection describe` command accepts the `CollectionID` and `VersionID` returned by schema registration. The IDs resolve after the directory reopens. An unknown collection ID returns an empty array. An unknown version ID reports that the version was not found.

```sh
# The initial Users version above has the same collection and version ID.
users_id=bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq
doccli collection describe --collection-id "$users_id"
doccli collection describe --version-id "$users_id"
```

The HTTP adapter keeps the checked canonical session in process. A valid PATCH sends one mutation and waits for its durable result. The session distinguishes an applied update, a missing document and a tombstone. The framed typed client uses the same checked transition and maps tombstones to its existing wire status.

## Request scope

A schema POST accepts one or more independent scalar collection declarations. Each collection can have one or two nullable `String`, `Int` or `Boolean` fields. Document creation accepts a single JSON object or an array of objects. The service supports point reads, updates, deletes and retained reads with `show_deleted`. HTTP request entities are limited to 4,096 bytes.

The stock `defradb client query` command sends a JSON request to `POST /api/v1/graphql`. Select one collection and its scalar fields, `_docID`, or `_deleted`. The collection and fields can have aliases. Supply `docID` to select one document or omit it to scan the collection. For example, `{Users(showDeleted:true){name _deleted}}` includes retained documents. A missing document returns an empty list.

Use `offset` and `limit` to page through the visible rows. For example, `{Users(offset:2,limit:3){name}}` skips the first two documents and returns up to three. When `showDeleted:true` is set, the offset counts retained documents too. A zero or null limit leaves the number of results unbounded.

An array POST returns the document IDs in input order. The service validates every member before publishing the collection journal. If a member conflicts, the request returns HTTP 409 and none of the documents are created. An empty array returns `[]`.

Run the batch example to submit a duplicate, retry with two distinct documents and read both after restarting the service.

```sh
python3 -B ports/defradb/natural_rest_server/batch_example.py "$work/build"
```

Schema creation uses the display metadata returned by Go `a19570c8`. On Go `53f0e76a`, the Flags and Items schema-add bodies instead used numeric field-kind and CRDT enums and placed the `Fields` member earlier in the response object. The older stock CLI decoded both. Its other 86 of 88 responses in the Boolean workflow matched.

## Run the parser regressions

The syntax test checks nested failures, trailing input and exact output capacity. The value-span test checks token kinds, offsets and bounded inputs. Both accept a locally built shared library and use Python’s standard library. [Syntax regression](../natural_json/test_syntax_error.py) · [Value-span regression](../natural_json/test_value_span.py)

```sh
VIVE_STDLIB="$PWD/core/std" core/.lake/build/bin/nativeC export \
  ports/defradb/natural_json/value_span.vive json_value_span vive_json_value_span > "$work/value_span.c"
cc -std=c11 -O2 -fPIC -shared -Icore/runtime "$work/build/syntax_error.c" \
  "$work/value_span.c" -o "$work/parser_checks.so"
python3 -B ports/defradb/natural_json/test_syntax_error.py "$work/parser_checks.so"
python3 -B ports/defradb/natural_json/test_value_span.py "$work/parser_checks.so"
```
