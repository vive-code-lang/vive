# Run the local DefraDB document service

`natural-rest-server` serves scalar collections over REST and GraphQL on IPv4 loopback. Start with the Python example to create a document, patch it and read it after restart. The server calls the checked [canonical document session](../bootstrap_typed_client/natural-documents.md) in process. For the integration with a pinned Rust DefraDB checkout, use the [port guide](../README.md).

## Build and start

From the Vive root on Linux, use the [Core toolchain](../../../core/README.md), Clang, `ar` and Python 3.11 or newer. The build script creates its output directory. Keep the executable with its `http/` shared library. [Build script](build.sh)

```sh
(cd core && lake build nativeC)
src=ports/defradb/natural_rest_server
work=$(mktemp -d)
"$src/build.sh" "$PWD/core" "$work/build"
python3 -B "$src/example.py" "$work/build"
```

The example starts and stops its own server on an ephemeral port with a temporary store. It prints the following document twice, once after patching John’s age and once after reopening. It also checks malformed JSON, GraphQL alias conflicts and a patch to a deleted document. [Example](example.py)

```json
{"_docID":"bae-03f1335f-0558-5c3d-8f5f-c688330cccc9","age":-25,"name":"John"}
```

To register collections interactively, start with an empty directory in the same shell.

```sh
mkdir "$work/database"
"$work/build/natural-rest-server" --directory "$work/database" 0
```

The executable prints `http://127.0.0.1:PORT`. Port `0` asks the OS to choose an available port. Stop with Ctrl-C. To reopen, repeat the launch command with the same directory and read the newly printed address. A directory collection owns `schema.graphql` and `documents.store`. For a fixed schema, launch `natural-rest-server SDL_FILE STORE PORT` with an existing schema file and a store path. [Server arguments](server.c) · [Directory registry](registry.c)

## Create a collection and document

In a second shell with the stock Go `defradb` CLI on `PATH`, replace `PORT` with the printed port. The following commands register Users, insert John and query his fields using aliases. The returned ID is deterministic for this schema and these values.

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

A successful PATCH waits for the durable result. The session distinguishes a missing document from a tombstone. The final GET includes the deleted document and its retained fields. After restarting the server, update `addr` and repeat the GET.

The initial Users collection ID and version ID are equal. Both selectors resolve after restart. An unknown collection ID yields an empty list. An unknown version ID reports a missing version.

```sh
users_id=bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq
doccli collection describe --collection-id "$users_id"
doccli collection describe --version-id "$users_id"
```

## Request scope

| Request | Supported behavior |
| --- | --- |
| `POST /api/v1/collections` | Register one or more independent SDL declarations. Each has one or two nullable `String`, `Int` or `Boolean` fields. A successful group publishes in one directory rename. |
| `POST /api/v1/collections/NAME` | Create one JSON object or an array. IDs follow input order. A conflict returns HTTP 409 and leaves the whole batch unpublished. An empty array returns `[]`. |
| `GET`, `PATCH`, `DELETE` on `/api/v1/collections/NAME/document/ID` | Read, update or retire one document by creation ID. `show_deleted` includes retained fields. |
| `POST /api/v1/graphql` | Accept a JSON `query` selecting one collection. Select scalar fields, `_docID` and `_deleted`, with aliases for the collection and fields. |

HTTP requests admit up to 4,096 body bytes. In GraphQL, supplying `docID` selects one document and omitting it scans the collection. A missing ID yields an empty list. `{Users(offset:2,limit:3){name}}` skips two visible rows and returns up to three. `{Users(showDeleted:true){name _deleted}}` includes retired rows in results and offset counting. Zero or null `limit` is unbounded. [HTTP limits](../natural_http/http.h) · [GraphQL handler](graphql.c)

## Check batch and directory recovery

Run these scripts from the build shell. Each starts its own temporary service. The batch example confirms a duplicate leaves the journal byte-for-byte intact, then retries with John and Jane and reads both after restart. The registry example checks one physical owner per published collection. [Batch example](batch_example.py) · [Registry reopen](registry_group_reopen.py)

```sh
python3 -B "$src/batch_example.py" "$work/build"
python3 -B "$src/registry_group_reopen.py" "$work/build"
```

With the Go CLI installed, run the [directory example](directory_example.py). It first requests Users and an already registered Flags collection in one group. The failure leaves Users unregistered. A retry with Users and People succeeds in declaration order. The script reopens the catalog, checks both ID selectors and updates a stored Boolean.

```sh
python3 -B "$src/directory_example.py" "$work/build" "$(command -v defradb)"
```

The schema display format follows Go `a19570c8`. In the recorded Boolean workflow, Go `53f0e76a` used numeric field-kind and CRDT enums and serialized `Fields` earlier in two schema-add responses. Its CLI decoded both formats and the other 86 of 88 responses matched. [Original comparison note](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/defradb/natural_rest_server/README.md#request-scope)

## How GraphQL aliases are validated

`{Users{z:name z:age}}` assigns two fields to the same response name, so validation reports a conflict. `{Users{z:name z:name}}` repeats the same selection, so each result emits `z` once.

The decoder borrows field names from the encoded plan. The server lends `point_plan` and `point_field` records to Surface through member bindings resolved against the C header. Fields are grouped by response name. A backward pass links each field to the end of its run of identical selections. The iterator follows these links in request order to enumerate conflicting pairs. For `n` selections and `k` reported pairs, validation uses `O(n + k)` name comparisons. The row writer uses the same links to skip repeated selections. [Decoder](../natural_graphql_point/plan_wire.vive) · [Bindings](point_plan.members) · [Run lookup](../natural_graphql_point/plan_fields.vive) · [Conflict iterator](../natural_graphql_point/plan.vive) · [Validation](point_plan.c) · [Row writer](graphql.c)

## Run the parser regressions

In the build shell, link the generated syntax worker with the value-span worker. The first check covers nested errors, trailing input and bounded output. The second covers token kinds, offsets and scratch capacity. [Syntax regression](../natural_json/test_syntax_error.py) · [Value-span regression](../natural_json/test_value_span.py)

```sh
VIVE_STDLIB="$PWD/core/std" core/.lake/build/bin/nativeC export \
  ports/defradb/natural_json/value_span.vive json_value_span vive_json_value_span > "$work/value_span.c"
cc -std=c11 -O2 -fPIC -shared -Icore/runtime "$work/build/syntax_error.c" \
  "$work/value_span.c" -o "$work/parser_checks.so"
python3 -B ports/defradb/natural_json/test_syntax_error.py "$work/parser_checks.so"
python3 -B ports/defradb/natural_json/test_value_span.py "$work/parser_checks.so"
```

## Check a GraphQL point plan while editing

From the Vive root with `nativeC` built, compare the request parser, plan opener and validator with an independent oracle for `Book { year: Int title: String }`. The probe checks field selections, source order within alias groups, borrowed name bytes and ordered conflicts in process. Success reports `"qualified": true`.

```sh
probe=$(mktemp -d)
export VIVE_STDLIB="$PWD/core/std"
./dev consumer defradb plan --build "$probe/reference"
```

To compare revisions, keep that reference build and run the next command from the candidate checkout, using its built compiler and standard library. Add `--query '{Book{z:title a:year z:year}}'` to focus on one request.

```sh
export VIVE_STDLIB="$PWD/core/std"
./dev consumer defradb plan --stock "$probe/reference" --build "$probe/edit" --capture "$probe/case"
```

A mismatch reports the first differing field and writes `case.json` under the capture directory. Reduce the case by removing selections and aliases that preserve the discrepancy, then recheck the reduced case after each edit. For a capture against the independent oracle, omit `--stock`.

```sh
./dev replay "$probe/case" --stock "$probe/reference" --build "$probe/edit" --reduce "$probe/small"
./dev consumer defradb plan --stock "$probe/reference" --build "$probe/edit" --case "$probe/small"
```
