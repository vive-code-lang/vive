# Checked interface expectations

Use `./surface/vive core-api` to inspect the declarations that Core makes
visible to a module. The [client](client.vive) imports two providers that
each declare a private `helper`. Core checks nine procedures across the
three files. The client publishes its own procedure and re-exports six
selected procedures. Inside the client, `--within` also shows the
qualified spellings, such as `provider.issue`.
The [independent expectations](facts.json) describe what the caller can
observe, including the nominal types, parameter order, occupancy of each
slot on entry and on both exits, and the source of each returned borrow.

## Query adapter

From the repository root, build the tools with the [pinned Lake](../../../core/README.md#try-it).
Compare the public view of the client with the view from inside the provider.

```sh
./dev build
./surface/vive core-api surface/tests/interfaces/client.vive
./surface/vive core-api surface/tests/interfaces/provider.vive --within
```

In the first response, both helpers are hidden. The client can name `Secret`
and `Ticket` in signatures but their fields are private. In the second
response, the provider can see its own helper and both types' fields.
Procedure order follows the loader, which visits the entry module first
and its imports depth first. Compare the sequence as returned.

By default, the running Surface compiler checks the linked source on every
query. Once built, it can answer without Lake. To refresh and run a separate
tool, pass `--core-query interpreted` for the Lean script or
`--core-query compiled` for the declarations executable. `--lake PATH` or
`LAKE` selects an external toolchain and defaults to interpreted mode.
See the [query timing study](../../authoring/declaration-query/README.md)
for historical measurements of those two external engines.

Use `./vive core-api std.search --select lower_bound` to query the
standard library. The dotted name still selects the SDK if the project
contains a file named `std/search.vive`. Use `./std/search.vive` to
require the local file.

## Selected declarations

Repeat `--select NAME` to retrieve just the named procedures and the
types they depend on. Selection happens after Core checks the full graph.
The visible declarations keep their order in the provider.

```sh
./surface/vive core-api surface/tests/interfaces/client.vive \
  --select consume --select try_consume --select secret_field
```

| Procedure | What to inspect in the response |
| --- | --- |
| `consume` | The `ticket` slot is occupied on entry and vacant on both ordinary exits. The `error` slot is occupied on the error exit. |
| `try_consume` | The `ticket` slot stays occupied on refusal, so the caller gets its ticket back. |
| `secret_field` | The returned `field` borrows from the `data` parameter. The declaration identifies the source of the borrow even when the underlying record is opaque. |

Use the [selection cases](selection.json) to check privacy, transitive type
dependencies, unknown names and duplicate selections. A declaration query
reports checked facts. For actual acquisition, cleanup and provider calls
use the [resource tests](../resources/README.md). See the [selection cost
study](../../authoring/operations/CONTEXT.md) for the size of the resulting context.

## Diagnose a rejected query

The [invalid fixture](invalid.vive) abandons an acquired ticket. This
command should exit with status 2, leave standard output empty, and emit a
JSON diagnostic on standard error. Look for `S_CORE_REJECTED` and the
message that `ticket` must be vacant. A missing input file or a failed
tool invocation produces status 3 with `tool-error`.

```sh
./surface/vive core-api surface/tests/interfaces/invalid.vive
```

The [rejection cases](rejection-status/cases.json) exercise both engines.
Their [runner](rejection-status/check.py) records raw Core and Surface
diagnostics with process statuses. It also inserts a fault while the
[typed read client](../operations/whole_read/lexical/README.md) still owes
an acknowledgement. Both declaration engines and source admission must
identify the live duty. Refusal leaves the existing export and map intact.
The [full replay](replay.py)
and [selection replay](selection.py) exercise the independent
expectations against the current source. For example, a rejected
`drop` identifies the imported `Envelope` that lacks a disposer.
The [original query receipt](../../../docs/spec/results/surface-query.json)
records the public and lexical projections, [cursor facts](../resources/interface-facts.json),
four changes to the observed data that the comparison detected, and two
later cases for disposal and provider edits.

## Recorded order correction

The freeze at `bfe19d5` placed imported providers before the client.
Correction `f9273eb` adopted Core's entry-first loader order. The
[expectations](facts.json) retain the original sequence and the reason
for the correction. The change affected enumeration across modules.
The thirteen formal parameter tuples, exit occupancy, borrow source,
opaque types and rejection expectations kept their original values.
