# Migrate draft 491 source to Vive 1.0

Run `./vive migrate` in a **Vive source checkout**. Give it the entry file, or the directory containing `vive.toml` for a package. It reads your program with the last draft compiler and prints a proposed patch. It leaves your files alone unless you pass `--write`. The same command covers locally imported files and selected source dependencies.

Use this command only for draft 491 programs. For an older program, follow the [draft 490 to 491 guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/docs/migration.md) and [edition history](spec/CHANGES.md) first. Existing 1.x callers follow the [source compatibility policy](spec/CPU.md#compatibility-policy).

## Try the migration on a copy

Install the [Core toolchain](../core/README.md#try-it) and run `./dev build`. The first migration needs Git, tar and Lake. It builds an isolated copy of draft 491 from Git revision `909abda2d8ebb2e030e574c51fc78ad12e47ee42` and caches it in `.research-cache/draft491`. The next run refreshes the cache if the draft reader, its patches or its build script changed in Git. Concurrent migrations in the same checkout share one reader build. Python rewrite rules can use the cached reader. A shallow checkout may need to fetch the draft revision. The installed wheel does not include the draft compiler.

From the checkout root, make a temporary copy of the [packed access example](../tests/migration/packed.vive491).

```sh
work=$(mktemp -d)
cp tests/migration/packed.vive491 "$work/input.vive"
./vive migrate "$work/input.vive"
./vive migrate "$work/input.vive" --write
./vive run "$work/input.vive" main
```

Expect `"status":"ok"` and `"result":3082`. The draft used bytes for a built-in packed selector and cells for a named layout. The new brackets count cells by default. The patch marks the byte offset in `data.u16le[@1]` and keeps `data.Half[1]` in cells, even though both expressions pass through the same two fragments.

If one fragment index counts bytes in one expansion and cells in another,
the command leaves the files untouched. Give each call its own indexed
argument. For example, pass `data.u16le[i]` to the reader and
`data.Half[i]` to the writer in the draft. Migration can then mark just
the reader’s index with `@`.

## Upgrade your program

1. Save the draft sources. Run your own draft tests and record the public signatures and results that callers rely on.
2. Run `./vive migrate FILE`. If several entry files use the same templates, list them together so the reader sees their expansions. For a package, run `./vive migrate PROJECT`, adding `--feature NAME` for each selected feature.
3. Review the unified diff and diagnostics. If the current compiler rejects the proposed package, the reported paths name your source files and the line numbers refer to the proposed text. Unicode separators inside quoted values and comments stay on the same source line. If the command exits successfully, repeat it with `--write` to update the same sources. An unresolved rewrite or a failed check prevents the write. For changes that need human judgment, use the proposed patch as a starting point on a copy of the program.
4. Run `./vive check FILE` or `./vive test PROJECT`. Exercise both ordinary exits, any trap path and any host calls. Rebuild native bindings and repack compiled dependencies from migrated source.

For `build-lib`, compile C callers against the new header. Check argument
widths, signedness, [input modes](#check-native-input-modes) and
[result fields](#keep-a-draft-c-interface). For example,
[`between`](../surface/spec/examples/value-record.vive) now takes three
`uint8_t` arguments and returns its answer in `out0`. The draft header used
`uint64_t` and `out_v0`. If you pass 256, C converts it to zero before
Vive can reject it. Check wider inputs against the declared range before
passing them.

When a draft file imports a module that only declares types, migrate the caller.
For example, if `source.vive` uses `import shapes as sh;`, run
`./vive migrate source.vive`. The patch includes `shapes.vive` even if
the draft compiler couldn't run that file on its own.

If a script calls `./vive run FILE --entry NAME`, read
[`result` and `status`](../surface/BUILDING.md#choose-the-entry-point).
The draft’s `value` field is gone. A scalar Boolean result is JSON
`false` or `true`. The positional call `./vive run FILE NAME` returns
it as `0` or `1`.

Check `status` even on exit 0. A failed numeric check or borrowed read can change from
`trap` to `err`. Review the [arithmetic choice](#distinguish-refusal-from-a-trap)
before using `--write`. An out-of-domain record input can now be
rejected with `S_INPUT` (exit 2) before the call.

A package declares `language = "1"` in `[package]`. Its own version stays the same. Named modules list files under `sources`. Migration recognizes quoted TOML names such as `["package"]` and `'templates'`. Dotted or inline package declarations become a `[package]` section. Inline module arrays become `[[module]]` sections. Example declarations inside multiline metadata strings stay intact. The command preserves Unicode file names and the old loading order when combining file lists. If a base package or named module implicitly loaded a sibling, migration lists it under `[package]` to preserve any exported procedures, nominal types, input groups, named frames or byte layouts. For example, if only the module `reader` imported that file, the sibling’s `sample_flag` keeps its unqualified name beside `reader.main`. If only selected features load the sibling, each gains an entry in its own `sources`. Selecting two of those features together loads the sibling once. Its exports remain optional.

A braced `module sample;` in the package’s own `sources` exported bare
names such as `echo`. Migration drops that header and keeps `echo` at
the root. For a local import such as `import local.inc as c;`,
migration writes `import "local/inc.vive" as c` with a path relative
to the importing file. Two roots can keep distinct workers with that
name. If the draft published generated types or workers such as
`module_12_local_2e_inc_add`, public imports preserve their names.
A later redundant listing of the file in `sources` disappears so its
short names stay out of the package interface. A
[C export](#keep-a-draft-c-interface) can select an imported worker by
its generated name.

If a public file import would also export `reader.sample_flag`, migration writes a sibling such as `lib_exports.vive`. The manifest selects that file to keep the original package names. The file import still works for other callers.

Migration selects previously implicit dependency calls and types by name, even when the dependency declares only types. A named dependency import includes both the package and module, such as `import helper.tools as t`. For the standard library, it uses a selected module that exports the name or adds the defining module to `std.modules`. Check alternate features and provider choices separately.

**Repack every draft `.vpkg` from migrated source, even if the compiler accepts the old archive.**
A draft interface can omit local function roles or selected cell names.
For example, an exported fragment can pass `..` inside a local function.
If both the fragment and the function supply `i`, an old archive can
forward the fragment input even when the function owns that name.
The archive lacks the source needed to migrate it. Run
`./vive package pack LIBRARY -o library.vpkg` in the new checkout,
keeping your [publication options](../core/design/packages.md#what-a-library-publishes).
Rebuild and test callers against the new archive.

A draft client could use `Small` from its own `codec` dependency and
`Wide` from a second version reached through `bridge`. Migration keeps
the direct key `codec`. It adds a key such as `codec_v2` with
`package = "codec"` and the path and features of that version. The
client can then write `import codec_v2 (Wide, wide)` and keep both
types in its public inputs. If the first version exports a procedure
also named `Wide`, the patch can import `Wide as Wide_call` and rewrite
its calls. This also works with file imports and `--core-library`.
A written call abbreviation can supply the separate name. If a file
reexports the procedure, its public name stays `Wide`. The same applies
if the package publishes `Wide` in a sibling file or through a C export.
The patch can name the private type `Wide_type` and update declarations,
type arguments and template inputs that use it. For example, a draft
`private type Wide = Index` can become `type Wide_type = Index`.
If `Index` also supplies codes, `Wide::Full` can become `Index::Full`.
A static row can keep the original name for a generated procedure and
supply the new type name in a separate cell.

For a generic `Index<T>`, the patch gives the alias the same number
of parameters, as in `type Wide_type<T> = Index<T>`.
If a family selects both a scalar and a generic type, the patch passes
the number of parameters and emits the matching declaration with `static if`.

A family that used one input for both roles can take the worker as a
separate input. The same generic expression can call a worker in one
expansion and convert a scalar in another. The patch keeps the operation
selected by the draft evaluator in each caller.

Files in `[package].sources` share public types. Files of the same named
module do too. If a local closure shares a sibling’s type name, migration
keeps the type and renames the closure and its calls, for example to
`expected_fn`.
The same scope matters for cases. Suppose a sibling declares
`type Score = Grade<word>` and `Pass` is a case of `Grade`. For a
call on a word named `Score`, the patch can open
`methods Pass as Pass_method` and call `Score.Pass_method(1)`.

If the client also declares a type called `codec`, the first
import gets a different local qualifier, as in
`import codec as codec_ (Small, Wide as Wide_call, small)`. If a dependency
key names a local module or contains a character such as `-`, migration adds a
second key that selects the same package. If `dependencies` is an inline
TOML table, the patch inserts new entries inside the braces.

File imports list the declarations the caller uses, including interfaces and the types of newly declared locals. To preserve a [late read](../tests/migration/call_order.vive491), migration evaluates the intervening argument before `invoke` and selects any [imported aliases](../tests/migration/call_order_provider.vive491) needed to bind its original type. For a call into a separate value module, the reader takes the argument modes from the published signature. If the draft reached a provider through another package, the patch adds a direct dependency with the same SDK selection or relative manifest path and features. When two dependencies have the same short name, the patch can introduce an alias such as `std.native.flushed_f32 as native_flushed_f32`. For example, `types Lane: Box` and `calls lane: measure` can become `import "lane.vive" (LaneBox as Box, lane_measure as measure)`. For a wildcard, migration selects the names resolved by the draft reader. A public import lists the names previously re-exported. A separate private import can shorten them inside that file. Review generated names in templates with the callers you intend to support.

An import and a local signature could share a name in draft 491.
[Two instances of the same worker](../tests/migration/signature_provider.vive491)
could then select different input groups. Migration qualifies the imported name
or passes a selected alias to the worker. If a public import must keep its name,
migration renames the private group. If a public group conflicts with a
reexported worker, code family or template, the report asks you to rename one.

A draft `head tail := data[..a], edit data[b..]` opened the two windows
in order. An unused `head` could expire before the edit. Migration
[splits these declarations](../tests/migration/window_order.vive491)
so an invalid prefix still skips later argument edits. If a later cut reads or
forwards a name the tuple shadows, a `place` alias makes the new binding visible
after the last initializer.

In a tested call on packed cells, draft 491 converted the offset and
count to bytes after evaluating both bounds. Migration adds a `guard`
using the parent's `.stride` where that conversion can overflow.
Overflow takes the enclosing failure path and skips later arguments.
If both conversions succeed, a window beyond the parent's extent
still takes the call's local refusal path after all arguments run.
In the [window test](../tests/migration/window_order.vive491), a static
loop supplies the label `value` and leaves `bias` at its default. The
call to `tick` for `value` still runs only after both bounds convert to
bytes. A bare `..` can supply several inputs. If two expansions need
different written overrides there, migration requests review.
Under [`if !try`](../tests/migration/call_loop.vive491), a short window
enters the first arm without transferring the caller's resource. If the
worker runs and returns the resource on refusal, that same arm sees its edits.
A one-line `else` becomes a block if it needs a refusal label. An
`else if` call evaluates its arguments only when control reaches that arm.

In the same example, `Probe` uses `{point}Index` to select two windows.
Its first row gets `start` from a default. The second uses `next`.
A composed name takes its scope from the first part. Migration passes
both prefixes into `Probe` so the first row reads the caller’s `startIndex`
place alias and the second reads the `nextIndex` word.

A draft frame call could read a saved window coordinate from a shadowing
local. Calls could also take a packed window's stride from that local.
Migration requests review and leaves the source unchanged in these cases.
In the [shadowed window example](../tests/migration/window_shadow.vive491),
`pos` still names the outer `i` and `cells[0,1]` selects a two-byte cell.
To keep that meaning, rename the inner bindings and retry. To keep the
draft result, write `data[i,1]` for the inner index and
`cells.bytes[0,1].u16be` for the one-byte range.

Draft 491 could lend an indexed array before selecting a row to edit.
In [this example](../tests/migration/indexed_packed.vive491),
`mark(rows[i].bytes.u16be[..], advance(edit i)?, edit rows[i].score)?`
reads row 0 and edits row 1. A missing row skips `advance`. The migrated
`main` returns 4420. Migration copies the array at that operand with `receiver_value(rows[i].bytes)?`
and keeps the original projection and bounds. This also preserves a plain
`rows[i].bytes[..]` read. If a later operand could edit the original
array, a copy could hide that change. Migration asks for review. To keep
a later write visible, save the original index, check the row before
running the edit, then read the updated array at the saved index.

Draft 491 could also edit a window through a snapshot of a `mutview`
element. A fault skipped writeback. Edits through a direct window can
remain visible on fault, so migration requests review and leaves the files
untouched. To preserve writeback in the [fault example](../tests/migration/indexed_fault.vive491),
call `head(edit rows[i].data, stop)?` and add
`fn head(edit all:mutbytes, stop:word):word => mark(edit all[0,1], stop)?`.
This selects the whole field for editing and cuts the window inside the worker.

When you migrate a provider alongside its caller, the patch keeps the
provider's input modes and imports that source by relative path. For
example, a bundled `base64_write_quad` now takes `dst`, while a migrated
draft copy still takes `edit dst`. Keep modified SDK sources in your
project and leave the draft compiler cache intact. A symbolic link to a bundled
directory, module or package still selects the installed library. Migrating a
client leaves those files in place. If a NumPy client uses a CPython export,
the converter adds `cpython = { sdk = true }` as a direct dependency. If draft 491
cannot find a module or its checked provider through a symbolic link, use the
reader with its original library tree.

A source file can still expand its own assembly fragments. If it imports
a fragment the new SDK no longer exports, migration names it for review.
For example, `Crc32Tail` is now private. Use
[`crc32_ieee_update`](../core/std/native/crc32.vive) to update a checksum.

The draft `IntoPairs` family selected a worker to close its pair iterator.
Migration [passes that worker by name](../tests/migration/sdk_pairs.vive491).
For [`ByteLookups`](../tests/migration/sdk_lookups.vive491), the patch passes
the selected byte and row workers after the packing flag. The generated
`byte_lookup` and `byte_lookup_rows` calls borrow a writable `mutbytes`
window. Pass the destination without `edit`.

For [`IntoSequence`](../tests/migration/sdk_sequence.vive491), migration
finds the prefix shared by the four selected workers. For example,
`instantiate IntoSequence Cursor Deque deq deque` selects
`deque_pop_front`, `deque_pop_back`, `deque_len` and `deque_release_empty`.
The generated `into_len` takes `&iter`. If the workers use different
prefixes or the length worker requires edit access, migration leaves
the sources unchanged.

A draft file can instantiate a [family](../tests/migration/width_workers.vive491)
using public types from its [importer](../tests/migration/importer_types.vive491).
Migration adds a named import of those types. If the entries select different
providers, it asks for review and leaves every file unchanged. If the entries
share a separate file of type declarations, supply it with `--core-library`.

When a family takes a table from a package dependency, the caller’s new
import selects that table. If a public procedure launches workers only when
the family expands in another file, migration adds `!{spawn}` to the
declaration in the family. A `fork` or `parallel` in a
[skipped static arm](../tests/migration/skipped_workers.vive491) also
adds `!{spawn}` to the public worker and its checked public callers.
All specializations of a public declaration share this bound, even
when the selected arm does not launch.
Migration follows a skipped direct call when its target names one worker
in scope, including a declaration introduced by an imported family.
Checked private instances keep their own call edges.
Both the [importer](../tests/migration/skipped_launch.vive491) and the
provider declare a private `adjust`. The family’s default selects the
importer’s worker. Migration passes it explicitly even though the call
and the declaration are both skipped. When a parallel call spans several
lines, each worker keeps its original scope.
When a family supplies the launch keyword or a fork’s required `with`,
migration uses the expanded instruction to edit the original operand cut.
If a direct call gets its optional marker from an input, migration asks
for review even if the draft observed the call in a skipped arm. The
input could name a place in another specialization.
Surface writes `invoke parallel` once for both frames.

If a package exports a linked procedure through `[exports]` or
`[[exports]]`, migration publishes its original worker and the nominal
types used in the C header, including nested fields. This also works for
selectors like `Commands::*` and `Commands::*_item`.
If the package roots leave an exported name unpublished, the tool adds a
file such as `vive_exports.vive` to the package sources. Even a package
with `sources = []` can keep a C type such as `vv_owned_Mutex` this way.
When the C worker and a linked record share a name, a separate module
such as `header_types` publishes the record. If the root already publishes
a type, frame, catalog, interface, family or fragment called `Entry`, the
linked C worker can move to `header_workers.Entry`. The C symbol stays
the same. To call that worker from the command line, copy its new name
from the manifest and use `--entry header_workers.Entry`. If the worker was part of a
wildcard selection, migration lists the procedures selected by that
catalog explicitly and updates any matching native placement lists.

Two draft files could publish an interface and a type under the same
name. The type keeps its name. For example, migrating the draft queue
adds `image_exports.vive`. This file publishes `image_Editor` and
keeps the method `Editor_paint`. The declarations in `image.vive`
still use `Editor` locally, and a C client still sees `vv_obj_Editor`
for the dynamic type declared in `lib.vive`. Migrate a dependent
project with its provider so method calls and implementations select
the new interface name. A client can keep its own private interface
by selecting the imported type under an alias such as `Editor_type`.
When two interfaces share a name, the patch selects each member
from its defining file or package. This works for private interfaces
and declarations generated by a family or a static loop.
If the receiver in `queue.paint(...)` is a local variable, a new
import can use `queue as queue_` to keep the call on that variable.
A draft receiver could choose a local function. When `row.local()?`
selected a local `Counter_local` taking `&Counter`, the patch writes
`Counter_local(&row)?`. A shared fragment takes the selected worker
as a syntax input. If the workers access the receiver differently, a
static branch keeps each call in the scope where its place and indices
were written. The [receiver example](../tests/migration/receivers.vive491)
reads `box.item.n` and then calls `box.item.score(change(edit box)?)?`
in the same array literal. A private function with a `val` input copies
`box.item` at its original position, before `change` edits `box`.
An editing worker still gets the original field.

In `box.total(change(edit box)?, factor: 2)?`, the draft edited the
whole `box` before copying it. The patch saves the result of `change`
first and leaves the omitted `bias` at 1, so `total` returns 11.

A tested receiver call can put a result place after a named input.
The patch writes the inputs in declaration order and fills each omitted
default. When `{slot}` supplies the name `factor`, the call to `total`
passes 0, the default 1 for `bias`, the saved result of `change` and
the place `repeated`. The edited counter is 9, so `repeated` receives 10.

The test keeps the selected frame’s input modes. In the same example’s
nested loop, `before` reads 3 and `after` reads 9 when the window fits.
The patch inserts each worker’s trailing defaults before the result place.
`before` adds 1 and `after` adds 2 and 3, so they return 4 and 14.
Both evaluate `change` before the length check. Each unrolled test has
its own refusal label, so a short window takes that iteration’s `else`
arm. The retry has no `else`, so a short window skips its increment.
In the [window example](../tests/migration/window_limits.vive491), the caller
saves the inputs in order and increments `seen` even if the byte window
is too short. The result place stays in the call.
When a shared fragment or family calls different interfaces, the patch
passes each caller’s choice as an input. The
[counter and closure](../tests/migration/delegation.vive491) both use
`item.apply(...)` in one fragment. Each expansion still calls its own
interface. The patch can also preserve a qualified
call in a skipped `static if` arm if the draft supplied its name.
For example, a nested `static for op in [paint]` supplies the member
in `Editor.{op}(...)`. The tool can also use a named table of stored
rows. It leaves skipped ranges unexpanded.
For a skipped call such as `item.paint(...)`, the patch can add a
`methods` selection when the checked types of `item` in that worker
agree on the same interface member. If two interfaces provide `paint`, the patch
can give each member a distinct local name. A shared fragment receives
that name from the caller.
The export file also republishes any generated types, workers and
checked word entries used by native callers.
Update these lists when you add new procedures.

A family or fragment can also share its name with a worker from
another dependency. A separate import such as `Entry as Entry_call`
lets `instantiate Entry(name)` expand the family and `Entry_call(3)?`
call the original worker. If a type from a third provider also uses that
name, migration can select the type as `Entry_type`. Its declaring module
stays the same.

[This file](../tests/migration/fragment_codec.vive491) imports two fragments
named `More`. After migration it expands the private one as
`More_template` and publishes the other as `More` for
[the caller](../tests/migration/fragment_issuers.vive491).
The relay takes the selected name as a syntax input. The static loop
keeps `Add` and `More` for the generated worker names and passes
each private fragment in a separate column.

If a module publishes both a worker and another declaration under the
same name, rename one and update its uses. Do the same for a value type
and an interface with the same public name. If an import qualifier shares
a name with a declared or imported value type or interface, use `as` to
rename the qualifier and update references to that module.

The tool gives a new import a distinct qualifier if the draft uses
that name to write through a mutable byte view. If the draft already
uses it as a module qualifier, rename the import and update its module
references before migrating. Keep the view name on each byte write.
[Example](../tests/migration/byte_writer.vive491)

An imported fragment could index an immutable table visible only to the
caller. Migration selects the table in the import and passes the name
or the indexed default through the expansion. In the
[palette example](../tests/migration/palette.vive491), `Prices` selects
`Price_{key}` from the caller, and `Total` reads the first row. The
offset `Ends[1]` still counts cells. In the `first` default,
`Price_A[0]` reads 7 from the caller's table. `Price_A::Full` selects
the private variant's second case in the file that wrote the default.
Migration gives the table its own name. `CheckPrice` receives the
sum, 8, even though it belongs to a third file. The rows in
`Total` select `Sale` and `Full` in turn. Both reads of `rate`
use the renamed table, giving 7 and 9.

Different files could also supply a table and a code family with
the same name. The caller in this example owns a flat table `Band`.
Migration imports the family as `Band_codes`. The `quote` default
adds `Band[0]` to `Band_codes::Low`. The inner loop visits the
members of `Order` and `Band_codes` in their respective rows.
`Band_cents` selects the family's `Band_codes::cents` column.
The caller also owns the codes `Ink`, so it keeps `Ink::Red`
and imports the table for `Ink_units` as `Ink_table`.

A draft `columns:` directive supplied types to subsequent tables.
Migration puts the resolved types on each schema. In the
[defaults example](../tests/migration/column_defaults.vive491),
`columns offset id width:u16` becomes `columns offset:u16 id:u8 width:u16`.
The same example instantiates `Select` with a numeric ID and a byte string.
Migration adds a family parameter `T` and writes `columns {field}:T=item cost:u8`.
Each `instantiate` supplies the selected type, `u8` or `bytes`. If the
draft read `columns` as a code member in one expansion and a schema in
another, split the family into two declarations.

A family could inherit each caller’s `places:` default and named place
types. List the entry files together so the patch can preserve each choice,
including a type alias local to one caller. For the
[Advance family](../tests/migration/caller_widths.vive491), the item and
result have the same type, but the carry can have a different width.
Each `instantiate` supplies both types. The worker uses the item type
for its input, the conversion of `1.bits` and its result. With a word
item and both inputs set to 255, an eight-bit carry wraps to zero and
the worker returns the original item. A word carry lets the worker
increment the item to 256.

In the same file, `Offset` computes an index from the caller’s `Tags::*.len`.
Both callers write `instantiate Offset offset`. Migration supplies each
caller’s tags and the number its worker used in the wrapping byte sum.
In the default for `Total`, the array dimension always uses the
catalog count. The final `Tags.len` reads 9 from a local record in
the two-tag caller and 3 from the catalog in the three-tag caller.
The totals remain 12 and 7.

Even two identical `instantiate` lines can choose different widths.
In [Step](../tests/migration/numbers.vive491), each caller supplies the
type for `n`. The family passes that type to the `Increment` fragment
for the addition. With 255 as input, `small_next` wraps to 0 and
`wide_next` returns 256.

A draft family could take the labels for `struct Row ..Keys:word`
from the calling file. Migration makes `Keys` an input and uses
`..{Keys}:word` in the record. A literal `..Keys:word` now uses
the family's own collection.

Migration writes `static for field in T(..)` when the draft selected a
record. A bare name selects a table or code family. Inside `fn count<T>`,
migration gives a shadowed record a private alias outside the procedure.
If one loop selected both records and catalogs, migration passes the
selector separately. An enclosing row can carry both the original
name and the selector, even when a call also uses the name as a type.
For installed templates such as `std.record_fields.CopyFields`,
migration passes the selector at the call. Other uses of the record
name keep their meaning.

For a template with no calls in the selected files, migration uses
written defaults, visible declarations and literal rows to recover
field selectors and code counts. An input whose kind depends on
the caller can still take a whole selector such as `Pair(..)`.
Migrate the library and its clients together when calls supply
different kinds or a default names a declaration the call creates.
For example, if a family with `shape=Pair` emits `Pair` and loops
over `shape(..)`, the client can pass `Pair` explicitly.

If a loop chose an imported code family or table with the same name
as a local type, migration keeps the collection in scope, giving it
a fresh name when needed.
A draft family could emit a table named `Weight` and still read an
imported `Weight` in the same call. Migration makes that earlier choice
explicit by passing the imported table under a fresh name. Selectors
inside an assembly instruction block or an imported assembly fragment
keep the same choice, even when a list forwards the table name.
A file that uses an [SDK assembly fragment](../tests/migration/east.vive491)
imports it by name even when its module has no ordinary declarations.
If two clients selected different imported tables named `Weight`, each
rewritten call uses its own provider.

In a draft file or package, `types Key: Cost` can make `sizeof<Cost>()`
read `KeyCost` while `Cost::grain` and `Cost::value[0]` use imported codes.
The type and the catalog can also come from different imports under
the same name. Migration gives the catalog a fresh import name and
keeps the type selection. When a list also uses the spelling to name
a worker, the rewritten row carries both the spelling and the catalog.

The draft could assemble `get_B` from `get_{key}` before a loop
selected `A` for `key`. In 1.0 the name follows the selection and
becomes `get_A`. Migration saves the original inputs and passes them
separately to helpers that assemble names. When the loop has one
written row, that row can carry the saved inputs alongside its cells.
A [joined label](../tests/migration/joined_selector.vive491) like
`{root}eft` can form one column and select several rows. When
`root=L`, the example reads the widths 7 and 31 from the two
successive selections of `Left`. The draft had already assembled
`BookLeft` from the default `key=Left`. Migration keeps that
spelling, so each row adds 2 to the width and the sum is 42. In
[this example](../tests/migration/initial_column.vive491) the default
still calls `get_B`, and a caller passing `{outer}` still calls `get_A`.
A [joined default](../tests/migration/default_prefix.vive491)
can read a caller’s columns in stages. With the default `slot=e`,
`L{slot}ft` formed `Left` before the row bound `L` to `H`.
With `{slot}` supplied by the row, `L=LH` and `slot=e` formed
`LHeft`, which the next row mapped to `Lift`. The converted
`Forward` passes both `L` and `{L}` and switches their positions
when it reverses the inputs. `Via` keeps the supplied `n` and
passes the selected prefix separately for its default. When `Relay`
supplies `R` for `root`, migration leaves `pair={root}e` and
`n={pair}ft::Width` implicit. They select `Heft::Width` (4)
because `R` carries `H`. Writing `Reft::Width` would return 31.
A [fixed suffix](../tests/migration/crossed_defaults.vive491) can
finish one name while another still depends on a row. Both callers
read `Lift` then `Rift` for `first`. Only the bare column `R`
supplied `H` to `second`. The patch gives the fixed suffix `ift` its
own default and passes the bare column as `{R}` where needed. When
only the prefix was deferred, `Delayed` receives `{n}slotft` so
`slot` stays part of the name.
The [first selection](../tests/migration/crossed_column.vive491)
can occur in a caller. An omitted default, a literal and a deferred
hole can reach the same helper at different stages. The patch keeps
each call’s original choice. If an inner loop
[selects a caller’s slot](../tests/migration/selected_places.vive491),
migration passes that slot to the helper that reads it. In
[Quote](../tests/migration/braced_catalog.vive491), the caller’s
row supplies `Book` while the helper’s input `{Book}` defaults to
`Web`. Outside that row, `Book` names the declared catalog and
the caller passes `Shop` for `{Book}`.

When a [nested selector reuses a type name](../tests/migration/static_type_columns.vive491),
migration gives the selecting column a fresh label and passes it to the
helper that reads the type. In `Select`, the caller’s `u16` supplies
65,535. In `Read`, the inner row takes each type from `kinds`, adding
255 and 65,535. Check that both calls still give a total of 131,325.
If one call site needs different columns across expansions, the patch
uses `static if` to choose the input where each column is in scope.
A [cast in a shared fragment](../tests/migration/static_cast_columns.vive491)
can select a primitive type from a row or the file's alias. Check each
call to `Wrap`. The selected types are `u16`, `u8` and `T` (`u32`),
so `main` combines their byte widths into 214.

A [nested static row](../tests/migration/static_type_rows.vive491)
can forward a default type to a helper. Check the arguments at both
calls to `Measure`. In `width`, `T` denotes the generic parameter,
so `sizeof` yields 2 for `u16` and 8 for `u64`. In `main`, `T` denotes
the file's `u32` alias and yields 4. The call to `triple` checks the
same parameter in an array. In `Triple`, the input `field` supplies
the name of the column. Its default in `Check` stays bare so `T`
inside the loop selects the complete `T[3]` type. Its size is 6 or 24 bytes.
`Triple` sets `Chosen` to the name `Item`. The next row binds
`Item` to the array. Following both selections keeps `T[3]` in
the generic caller's scope. In `Sum`, the first row binds `T`
to `T[2]` or `u8`. Selecting `T[3]` from the supplied list
uses that binding once.

`Tagged` receives two lists of different lengths. Each visit also
selects a number from `Extra`. For the width check, `High` takes
`Flag` from the enclosing row. That column must contain `u8` when
`Mark` is 1 and `u16` when it is 2. When migration writes a module table,
look for `T[2][3]` and `u8[3]` in its rows. The enclosing selection
of `T` has already happened. Together the two calls repeat the
additions in `Sum` four times. Their extra numbers and the longer
list's third row contribute another 88.

In `Measure`, `Kind` reads the current `Item` from the outer list.
Inside `Relay`, `It{suffix}` forms
another `Item` with the default `em`. The helper
reads the row's type. When the suffix is `er`, the row binds `Iter`
and the same helper reads the file's `Item` alias. The patch keeps
`Item` as a syntax input so both selections survive.

In the same example, `Pairs` calls `Forward` twice, each time
with two rows. `Forward` passes each row separately to `Read`.
Three calls bind `i` to the field of `One` and return 1. The
call with `Two` reads the caller's `i` and returns 40. This gives
a total of 43 even though each `Read` uses row zero.

A [composed row name](../tests/migration/joined_catalog.vive491) can
coincide with an input. When `S{tail}` forms `Store`, the helper
reads `Shop` and `Web` in turn. When it forms `Shop`, both reads use
the declared `Store`. Migration passes those catalog choices in a
separate column. A call outside the row also reads `Store`, giving 23111.

A deferred hole can also delay joining adjacent pieces of a name.
In [this example](../tests/migration/adjacent_columns.vive491),
two bare `B` inputs formed `PBB` before the loop. With `{B}, B`,
the loop selected `A` for both pieces and formed `PAA`. Migration
preserves both choices. It also keeps a bare member read like
`K::label` distinct from an input named `{label}`.

`Join` in the same example reads `PxAB` with its defaults and
`PBAB` when the caller passes `{x}, y, {z}`. Migration saves the
fixed prefix before the loop and copies later pieces in the scope
that selected them. For a single literal row, the copies use extra
columns of that row. Bare `K::y` reads `A` from the inner `y` column in
both calls. Migration orders the extra inputs so each caller
can leave its private defaults together in one omitted range.

Nested rows could select both sides of a code reference. In the
[price example](../tests/migration/row_prices.vive491), the first
`Quote` reads `End::End` and `Ink_S::Ink_S`. With the same arguments,
the [imported `Keep`](../tests/migration/price_rules.vive491) reads
`End::Left` from the caller’s catalog. The patch carries the selected
names in the row and quotes them so another column cannot change the
price. The five prices still form the word 57418.
If the row [forwards both names to a helper](../tests/migration/forward_price.vive491),
the selected member travels with its catalog. Here the helper reads
`End::End` (505). The earlier row's `Left` would give 504.
[Different rows can supply the two names](../tests/migration/qualified_price.vive491).
Here the outer row supplies `Shop` as the member, and the inner row
supplies `Shop` as the catalog. Migration keeps both selections at
the helper's read. `Shop::Shop` returns 445. Substituting the
caller's `item` catalog would return 145.
In the [indexed read](../tests/migration/qualified_column.vive491),
`Store::cost[0]` returns 113 even though another column is named
`Store`. Its catalog has one entry, so the sum is 114.
The draft can also [assemble a column name](../tests/migration/qualified_fee.vive491)
inside a helper. Here the caller supplies `cost` for `fee_{field}`.
Migration keeps the selected `Store::fee_cost[0]` (2).
Expanding `cost` again in the outer row would select `fee_Store` (3).
An [omitted input](../tests/migration/qualified_default.vive491) can
assemble the catalog in its default. Here `Price_{shop}` selects
`Price_First` (3) before the row binds `Last`. The second call
supplies `Price_Last` (4) explicitly. The result stays 34.
A [caller](../tests/migration/qualified_length.vive491) can also
request only the count. The [imported helper](../tests/migration/qualified_rates.vive491)
selects `Shop::*.len` (2). Following the earlier `item` would give 1.
A [column or mask](../tests/migration/price_columns.vive491) follows
the selected member. Here `End::End.cents` is 57 and `End::End.mask`
is 2, so the result is 572. A row can also select the suffix
itself. In [these two calls](../tests/migration/selected_mask.vive491),
the first uses the built-in mask (2) even though the catalog has a
column named `mask`. The second reads the `Price` column (29).

A fragment can take the [whole price expression](../tests/migration/operand_prices.vive491)
as one input. Migration passes `Fare::{Standard}.{low}` separately
because `Read` also uses the original `price` after the loop. The
rows read `Fare::Discount.high` (13) and `Fare::Standard.low` (3).
The string `"Fare::Standard.low"` keeps its spelling. In `Quote`,
the first row selects `Discount` for `Standard`. The rows of
`Square` then select `Discount` and `Regular`. An extra column
carries those choices to both occurrences of `price`. In the generated
`transfer` procedure, the inner `stop` binds `Standard` to `Discount`
and then `Regular`. Passing `Fare::{Standard}.low` to `Units` keeps
the two fees, 5 and 7.

In this [indexed byte value](../tests/migration/indexed_pair.vive491),
`Quote` selects the column and `Add` selects the catalog. The first
index reads a cell and the second reads its first byte. The patch
carries each selection with the row that supplied it. The bytes are
66, 68, 70 and 72, so the result is 66687072.
A [joined column](../tests/migration/joined_byte.vive491) such as
`{shop}_{field}` can also vary by call. Here `Take` reads both
ordinals from `Store::fee` in one call and `Supermarket::feeTax` in
the next. The first bytes are 65, 66, 71 and 72.
A [row can bind the joined name itself](../tests/migration/rotating_charge.vive491).
Here `Store_fee` selects `Store::fee` at night (6) and the standalone
table `Levy` by day (7). In the second call, `Port::tax` supplies
both charges (9 and 2). Migration carries the table and the ordinal
separately so the result stays 6792.

A [function can pass an indexed read](../tests/migration/caller_charge.vive491)
to a [fragment in another file](../tests/migration/charge_rows.vive491).
Here the function imports both [fee tables](../tests/migration/local_fees.vive491).
It supplies `Store::fee` and `Zone::tax` to the fragment, whose rows
read `Store::fee[1]` (6) and `Zone::tax[0]` (7).
In an [imported bill](../tests/migration/caller_bill.vive491), the
caller gets [`Store`](../tests/migration/bill_store.vive491) and
[`Fare`](../tests/migration/billing.vive491) from two files. It passes
`Fare::fee[Store::Night]` alongside `Store::fee`. The first bytes
of the two fees are 65 and 66.

In [two generated procedures](../tests/migration/generated_fees.vive491),
`Base_{stop}` names the base fee at the original stop. The inner
`stop` changes `Fee::Pier` in `ticket_Pier` and `Fee::Riverside`
in `ticket_Riverside`. Migration adds columns to the two loops and
passes the sum through `Route`. The fees are 31 and 35 at Pier,
29 and 33 at Riverside. Review the added columns when changing
the list of stops.

When a [guard skips a row or an entire call](../tests/migration/price_guards.vive491),
the [imported helper](../tests/migration/guard_rates.vive491) still
binds the inputs in the enclosing loop. The patch fills unused code
cells with `_`. Repeated labels keep their positions, so the two
active calls read 5, 4 and then 5, 5.
In the [count example](../tests/migration/dormant_count.vive491),
the first call skips `Count` in every row. Its `First` and `Last`
cells impose no requirement on the helper. The second call passes
`Color`. The patch keeps `book` as an input and reads its three members
with `book::*.len`.

The same rule covers [indexed prices](../tests/migration/index_prices.vive491).
Each row uses the selected catalog for both `{book}.len` and
`{book}.{rate}[0]`. The second call reads `Large::Large[0]` and
`Small::Large[0]`, which are 6 and 4. The catalogs have two rows and
one row respectively. The two calls still record 13, 13, 26 and 14.

A [joined column name](../tests/migration/joined_prices.vive491)
can also arrive through an input. Appending `PlusTax` to `Fare.base`
or `Fare_base` selects `Fare::basePlusTax`. Appending it to
`local_base` selects the local array `local_basePlusTax`. Migration
passes the selected operand through each static row to `Read`.
It removes the parentheses around `cell` so the index follows
the column directly. The three calls record 4443, 4343 and 6365.

In the [price input example](../tests/migration/rebound_price.vive491),
two loops change what `Store.fee` selects. The first loop reads
`Shop::fee[0]`. The second reads `Store::feePlusTax[0]`. Outside
the loops the original `Store::fee[0]` gives 3. Migration keeps
all three choices, giving 543.

A [byte view](../tests/migration/indexed_views.vive491) can already
contain an index. Here `Read` receives `Shop::text[1]` as its bonus
and reads byte zero, the letter D. For the next call from `main`,
the bonus comes from a local array. Within `Quote`, each row
chooses both the text column and its slot. The three sums are
136, 133 and 75.

A [row that mixes tables and columns](../tests/migration/mixed_charges.vive491)
keeps the table names `Levy` and `Zone_A`. The middle row uses
`Fare::rate`. The three indexed reads give 3, 7 and 5.

If a caller has a [local record named `Book`](../tests/migration/shadow_prices.vive491),
the patch passes `Book.len`, `Book.standard` and `Book.price` for that call.
The caller using the catalog passes `Book::*.len`, `Book::standard` and
`Book::price`. The fragment indexes each selected column or record
array at zero. The catalog gives 13 and 14, the record 79 and 78.

The draft could select the same code member twice. In
[this example](../tests/migration/inner_column.vive491),
the first call to `Paint` reads `Palette::left` and `Palette::right` literally.
In the caller's `Red Green` row those members select the columns
named `Red` and `Green` in `Paint`, which supply a different pair
on each iteration. The caller's `Blue Black` row keeps those two
colors. Migration spells out the pair at each call and uses a
static conditional when it varies by row.

The [field selection example](../tests/migration/field_binders.vive491)
passes a generic record in one row and a code family in the next.
Migration adds a template input that defaults to the original selector.
The caller uses the record alias and a generated static table that
preserves the code members and their assigned values.

When an outer loop selects different named tables, each caller can
supply its own workers and numbers. Migration puts the rewritten tables
beside the call and passes a prefix. The
[inner loop](../tests/migration/worker_rows.vive491) selects
`{table_prefix}{group}` in the caller’s scope. The
[client](../tests/migration/selected_calls.vive491) keeps its own
`clz` and `sample` and visits `PairSecond`, `PairFirst`, then `PairSecond`.
For `rows=Pair{side}`, migration places the prefix input before `rows`
so the default can use it. The caller can select a different table at
each iteration of its own `static for`.

In the same example, `ClientSample` sets `static n := position` and
calls `client{n}()`. The importing file declares the workers, so
migration passes `client` from that file. The fragment still computes
`n` locally. At position 1, the direct call and the entry in
`static for sample in [client{n}]` both select the caller’s
`client1`, which returns 256. The provider’s private `client1` returns 7.
If a `static if` skips the inner loop, the call passes `_` for its unused input.
The same rules apply when a package dependency supplies a fragment
that forwards a selected worker to another fragment. In the same example,
`instantiate Pass clear_count` supplies the target of `call W n ?` in a
physical procedure. Migration keeps that input bound to the client’s worker.
An [explicit output](../tests/migration/private_operand.vive491) such as
`tmp` in `invoke value .. tmp ?` can stay local to the fragment. Here `..`
forwards `x` and the caller’s own `tmp` keeps its value.

In a numeric `table`, draft 491 ignored the family in a column type such
as `u8<Event>`. Migration keeps `u8` and the original values. In a
`codes` declaration the family selects members, so the suffix stays.

Draft 491 could use a caller’s catalog in an array count, cell or byte splice.
Migration passes that catalog to the template. In the
[palette example](../tests/migration/palette.vive491), `Palette` takes
`Order` for its `rank:u8<Order>` column and `Ink` for `Ink::Red`.
`Layer` takes `Ink` because its default width is `Ink::*.len`.
Although the provider has a private two-case variant named `Ink`,
the caller’s single code sets the width of `Swatch` to one byte.
`Shade` forwards `Ink` and `Glyph` to `Mark`, which contributes
`Ink::Red` and `("!" ..Glyph.text)` to `static codes`. `Labels` forwards
the caller’s `Ink` and `Tint` to `CellNames`. The nested loop emits `Red_0`
and `Red_1`. If another file or package supplies `Glyph` and `Tint`,
migration imports both names for the caller even when only the
templates read them. Pass a catalog as an argument to select it in
the caller’s file. Literals and defaults resolve where written.

When two files use the same relay, migration keeps each worker’s
scope. In [GetAmount](../tests/migration/catalog_rows.vive491), east
imports `amount1` from [fees](../tests/migration/fees.vive491) and
west declares its own. Each passes `amount` through the relay as the
`root` input of `Amount`. Its call to `{root}{n}()` yields 17 in
east and 29 in west. West also passes `amount` when calling
`Amount` directly.

A single prefix can select names from different files. In the
[port example](../tests/migration/catalog_rows.vive491), `Port{lane}::Ready`
uses the [east caller’s](../tests/migration/east.vive491) `PortA` and the
provider’s private `PortB`. The [west caller](../tests/migration/west.vive491)
supplies `PortB`. Migration passes each replacement as a separate input
that defaults to the provider’s name. For a fixed list, an extra column
selects the input for each row. When callers choose the rows, migration
declares a private catalog of keys before its first use. Selections with
the same keys in one file share that catalog. Here `Port{lane}` and
`Link{lane}` share one key, so a single `static if` and `static else`
select the one-line worker for `A` or `B`. Longer bodies and larger
catalogs use a loop over the matching inputs. The
[client](../tests/migration/selected_catalogs.vive491) keeps each
caller’s row order and offsets. The rows remain the second input, so a
new caller can write `instantiate Status(extra, [B 3, A 4])` and use
the provider’s catalogs. To add a key, extend the generated catalog
and the branches or matching lists that use it.

Both callers import [fee codes](../tests/migration/fees.vive491).
East opens `Billing` with `types Billing: *`. The variant
`BillingFeeA` supplies the type `FeeA`, while the imported code
`FeeA::Rate` has value 3. The static selector `Zone{lane}` also
opens `BillingZoneA` even though the spelling `ZoneA` disappears
when the loop expands. West explicitly selects `FeeXB`.

When a local variant or scalar supplies the type and the provider
supplies only the codes, the import can keep the same name. `Check`
and the `Prices` assembly fragment take the prefix once. `Charge`
already takes the prefix as an input. East supplies `Fee`, so lane
`B` reads `FeeB`. West supplies `FeeX` and reads `FeeXB`. `Tax{lane}`
keeps the provider’s codes. If a local record or generated table
needs the collection name too, migration gives the import a separate
name.

The [quote rows](../tests/migration/fee_columns.vive491) pass
`Fee{lane}::Rate` and `FeeA::Rate` through `amount` and `value`.
Both rows read `FeeA` in lane `A`. In lane `B`, `quoteB` reads
`FeeB` and `baseB` still reads `FeeA`. The [caller](../tests/migration/selected_cells.vive491)
passes `FeeA` and the `Fee` prefix. A new caller can write
`instantiate Quotes FeeB FeeX`. Then `baseA()` returns 11 and
`quoteA()` returns 23.

A package can declare a variant `PortA<T>` in one file and
assign public codes named `PortA` in another. Migration adds a
sibling such as `lib_exports.vive` that exports the original
codes and declares `pub type PortA<T> = types.PortA<T>`. A
dependent imports both as `PortA`. If they come from different
modules, that selection belongs to the package. Each declaration
keeps its feature selection, and workers keep their module prefixes.
If the code file also borrows a `PortA<word>`, migration gives that
file a private type alias.

A file import in draft 491 could read even a private variant’s
zero-based tags. Migration preserves that order with
`codes PortA = Ready Idle` in the importing file. There
`PortA::Idle` means 1. In a dependent package, the public
`codes PortA = Ready=3 Idle` assigns it 4. A worker can still
receive and borrow `PortA<word>`. A private or sealed constructor
stays private. If you reorder the variant’s cases, update the local
codes too.

The same rule applies to shortened type names. If `types Port: *`
selects `PortA` as `A` and the caller declares `codes A = Ready=5 Idle`,
migration writes `type A<T> = ports.PortA<T>`. The parameter
`p:&A<word>` keeps the imported type, and `A::Ready` still means 5.
For a standard import such as `std.option`, a local code family
named `Option` keeps its assigned values alongside
`type Option<T> = option.Option<T>`. Sibling files that use the type
get the same alias. If a native export uses it, one file publishes
the alias with `pub type`. A dependency can supply the type without
declaring any workers. For example, siblings using `types Door: Event`
can share `DoorEvent<T>` while one declares `codes Event = Closed=3 Open`.

The draft could read a catalog or a local place through `Book.len` and
`Book.cost[i]`. Migration uses the selection recorded for each expansion.
In the [two-caller example](../tests/migration/catalog_places.vive491),
the first caller supplies `Book::*.len` and `Book::cost` and returns 24.
The second supplies the record fields `Book.len` and `Book.cost` and
returns 92. Separate syntax inputs let the shared fragment use both
pairs. The shared default `((Book.len).bits +% (Book.cost)[1])`
also uses both selections. The first caller gets
`((Book::*.len).bits +% Book::cost[1])`. The count keeps its
`.bits` projection and the index follows the column name directly.
The second caller keeps both record fields. The separate `cell` input
keeps its index for both callers. `Tags_hi::A.val.len` still measures
the byte field of the named code `A`. A selected row in a static loop
also follows the catalog or local field its caller used.

In the [array example](../tests/migration/catalog_widths.vive491),
`word[Book.len]` becomes `word[Book::*.len]` because the two codes
set the array length. The index in `xs[Book.len]` still reads the local
record’s `len` field and selects element 1. The family `Read` uses
one input for a type dimension, a catalog count and a record field.
Migration gives the type and `First_count` the same `Book::*.len`
input. The field in `First_read` still reads `Book.len`. The second
caller supplies 3 for all three uses. `Extra` sets the length for
`tail(extra)`. Migration copies `places extra:word[(Book::*.len + 1)]`
after the instance, so `tail` still accepts three words.

The static rows in that example reuse `Book.len` as a local field,
a catalog length and an indexed column. Migration follows each
worker’s checked selection. In `field_size`, the local field supplies
1 and the size of the catalog supplies 2 in `byte_count<u8[1+width]>()`,
so the function returns 4. `first_code` keeps its `Book::First` operand.
In `bound_count`, the new `Key::*.len` keeps the same owner even though
another input is named `Book`. The rows for `bound_field`, `bound_codes`
and `bound_last` need distinct operands. Quoting the selected owner in
`` `Book`.len ``, `` `Book`::*.len `` and `` `Book`::Last `` prevents the outer
row from substituting its input named `Book`. The same rule keeps
`bound_cell` on the local array element 9 and `bound_column` on
the catalog entry 5 when both workers read `item[1]`. The other
parameter, `Tape`, holds 31 at that position.

In `Book_field` and `Book_five`, the inputs `Key` and `Book` both name
the local parameter `Book`. The worker name distinguishes these rows.
Forwarding `item` through a second loop keeps the local value 1 and
the array width 2 in `Book_field`. The width is 3 in `Tape_field`.
In `Book_five`, both uses retain 5.

The draft joined the tokens of an ungrouped operand such as
`Book . len`. Migration preserves that name at a call or in a default.
The default for `Cell` names an indexed column. In `last`,
`field[field - 1]` reads `Book::len[Book::*.len - 1]` and returns 5.
In `select_len`, `field` still reads `Book.len` from the record.

In the same example, both calls to `Item` omit `field=Book.len`.
The first reads element 1 of the record’s array, which is 9. The
second reads the column at row 1, which is 5. Both add the size
of `u8[Book::*.len]`, giving 11 and 7.

`Measure` forwards a default to `Use`. Both callers get the width 2.
The value is 7 where a local `Book` supplies the field and 2 where
the name selects the catalog.
The physical procedure
`size` also counts the codes in its input type and in both dimensions
of the nested array passed to `type.size`.

`Combined` uses `bytes.len` to read a string's length and to count the
members of a catalog called `bytes`. Migration passes the instruction
separately and writes the count as `bytes::*.len`. Its second caller uses
`array.len` and `array::*.len`. Migrate templates that mix these uses
together with their callers so the reader can distinguish the two roles.

When no checked call uses a template, migration resolves catalog reads
through its declaring file and default arguments. In the
[standalone provider](../tests/migration/catalog_provider.vive491),
`Read` uses `Book` as the default owner. Its other defaults become
`Book::*.len` inside a type dimension and `Book::cost[0]` in a guard.
The sum becomes `(owner::*.len).bits +% owner::cost[0]`.
The `bytes.len` instruction measures a byte view. In the guard,
`bytes::*.len` counts the codes in `bytes`. In `Probe`, migration produces
`sizes:word[Book::*.len] := [sizeof<u8[Book::*.len]>(), Book.len]`.
Both dimensions use the catalog. The last `Book.len` measures the local array.
Include clients in the migration if their arguments change these selections.

In a skipped worker, parameters and locals shadow catalog names in
the body. Header dimensions still use the catalog. In the
[literal table example](../tests/migration/numeric_tables.vive491),
only the skipped branch declares the `Expected` codes and the `aux`
column. Its guard checks `i < Expected::*.len` and compares
`limits::aux[i]` with `Expected::flags[i]`. The lookup becomes
`limits::count[checked(i)?]`.

For an indexed column, migration selects the table or code family that declared it.
A draft [byte column and numeric table](../tests/migration/column_names.vive491)
can share both the owner and label. Migration gives the numeric column a
fresh label and rewrites its reads. When a template supplies the label,
all its expansions use the same suffix. The byte column keeps its name.
When splitting a flat name such as `Book_rate`, migration quotes the
selected family. Inside `static for Book in [Shelf]`, the new
`` `Book`::rate[0] `` still reads Book. The draft `Book.rate[0]`
becomes `Book::rate[0]` and reads Shelf. The same rule keeps
`Book_{field}[0]` on Book while the row selects the field.

A draft can build both names in a static row. For example,
`B{book}_ma{ending}[0]` reads `Book::mark[0]` when `book` is
`ook` and `ending` is `rk`. If the same split selects the correct
column in every row, the migrated expression keeps those inputs.
If a nested row would bind the new owner or label, migration
carries the name into that row in an extra column.

In `Book::Hit.{label}[1]`, a row can supply the name of a byte
column such as `cost` or a packed read such as `cost.u16le`. The
column keeps `[1]`. The packed read becomes `[@1]` to keep its byte
offset. If both kinds share the same brackets, migration asks you
to pass separate indexed expressions.

The [column example](../tests/migration/columns.vive491) changes a
fragment's default from `Tags_val` to `` `Tags`::val ``. A local byte view
named `Tags_val` keeps its original subscript. In a static loop's
literal list, migration updates the cells supplying the indexed name. The example's
tuple becomes `` (`Tags`::txt, Tags_txt) `` because the second name selects
a code member. Code members, record fields and named static tables
can supply indexed names too. Migration copies their rows into a
literal list at each static loop or inline initializer that needs
qualified columns. Later edits to the declaration will no longer
affect those lists.
In the example, `[item]` passes the outer row to the nested loop.
In the next loop, `{Tags_val}` marks a binder that substitutes only
inside braces. The bare `Tags_val[0]` still reads `` `Tags`::val[0] ``.
When the loop uses one name for both a code member and a column,
migration adds a tuple field for the indexed reads. In the example's
initializer, `Weights::{key}` still uses `Tags_val` in the first row,
while `key_indexed[0]` reads `` `Tags`::val[0] ``.

Migration writes `0x` in code assignments and unsigned column
literals, including defaults. In this example, `table=0X1` becomes
`table=0x1`. The quoted bytes `"0X3"` remain intact.

An indented code family now ends at the next declaration or at the
end of the file. Migration removes a trailing `=` or a closing
`end` and indents the rows. The
[block example](../tests/migration/code_blocks.vive491) keeps the
literal members `import` and `end` and the nested loop in a
generated family. In the argument to `Copy`, the comment between
the two colons moves to the end of the line to keep `Colors::Yellow` together.

If a template substituted a field, code member or call label, migration
wraps the bound name in braces. This also applies when a parenthesized
expression continues on the next line. In the
[continued example](../tests/migration/continued_names.vive491),
`Offset::{delta}`, `row.{lo}` and `sum({x}: 7)?` select `blue`, `hi` and `y`.
The result stays 37.

When the draft selected code families with `codes:`, migration puts
the family name on each member use. It joins split colons into `::` and
keeps any intervening comment after the selector. In the
[scoped example](../tests/migration/scoped_codes.vive491), the bare
`Blue.value` becomes `Color::Blue.value` and the static loop's
`::k.value` becomes `Color::{k}.value`. Inside `status_total`, the
nested loops keep their own `Status::{status}` selector. The local named
`Red` keeps its value. A [fragment default](../tests/migration/catalog.vive491)
such as `k=(sample + ::B)` becomes `k=(sample + Order::B)`, even
when the fragment saves `sample` from a call. In a
[fragment that reads a local at some calls](../tests/migration/member_defaults.vive491),
migration adds a parameter such as `syntax B_value=Order::B` for the body
and its defaults. A caller that used a local `B` passes it through
any enclosing fragment. An existing parameter named `B` keeps its
argument. In the same example, `::B` always selected a member. The
patch gives that selector its own `Codes` parameter. The generated
functions pass the family they selected with `owner` in the static
loop, so each reads the correct member.

An operand can also name a place created by a later `static expand`.
In the [draft fragment](../tests/migration/delayed_names.vive491),
the default `slot=field` creates one place per member. Passing `value{i}`
names the places by index. The patch writes `syntax slot={field}`.
To save the member used in `Names::field`, it can add a nested
`static expand {active_field} in [field]`. The caller can still read
`first`, `second`, `value0` and `value1` after both expansions.

In the same example, the draft read `in {rows}` as `in Units`, then
used the argument `Units=[1000]`. A whole collection argument now
resolves once. Migration writes `in Units` to keep the factor 1000.
In `Weight`, the two calls selected different bindings. Migration
passes `[100]` and `[10]` to a new input. Later changes to the
defaults won’t change those lists. If a selection is unresolved,
pass the final table or list explicitly at each call.

In the [provider](../tests/migration/selections.vive491), `Order::B`
has ordinal 0 and `sample(1)` calls `Route_sample`, which returns 8. In the
[caller](../tests/migration/selected_inputs.vive491), the ordinal and
result are both 1. The caller also defines `Unit` and imports
[`u.digit`](../tests/migration/units.vive491). Migration passes a
table or list explicitly where a selected name needs the caller’s
scope, including in a `static if` guard. In `Size`, the outer `T`
selects the table before the inner loop binds `T` to a type. In
`Layout`, both the alias `Un{tail}` and the record field `second:Unit`
resolve to the caller’s `u8`. The generated pair occupies two bytes.
The generated interface is public. Its `measure` member inherits that
visibility, and the following standalone function gets its own `pub`.
In `Wrap`, the caller supplies `Unit` for the resource field and
`ByteKey` for a physical input slot. Both are `u8`, so adding four to
the unpacked value of 253 with `+%=` yields 1.
The provider’s `Tag` and `Check` calls keep their defaults.
`Read` receives `[Route_sample]` in the provider and `[sample]` in
the caller. Direct calls inside `Combine` make the same choice.

Within a package, the draft could let `worker.vive` read the caller’s
`ByteKey` without an import. Migration passes the type to `Wrap`.
If a procedure or a local `static for` in `worker.vive` uses it, that
file also gains a named import for `ByteKey`.

In `Combine`, migration quotes the declared worker as `` `clz` ``
and writes `255` for `u8.max`. The provider passes `ctz` for the
built-in. The caller passes `` `ctz` `` for its declared function,
both in the row and for the direct call. `Sum` checks that an array
initializer and `static expand` select the same worker and integer.
The selectors can also use a list supplied as a template default.
`local_mix` returns 278 and `mix` returns 413. In `Offset`, adding
the caller’s ordinal to 255 returns 256.
The complete example returns 1089782. In a mixed
package, signature review uses the public value roles of
`units.digit` at its declaration site.

If one invocation needs several different lists at the same selector,
split it into one call per list. If the outer loop position contributes
to a generated name or value, pass that position to each call as well.

The first part of a composed name supplies its scope. In `Prefix`,
both `head{tail}::B` and `Or{tail}::B` select `Order::B`. Migration
passes `Or` for `head` and adds a defaulted input for the literal
prefix. The provider keeps both defaults and the caller supplies both
prefixes, so `local_prefix` returns 0 and `prefix` returns 2. Across
sibling packages, `rows=Endings` still selects the provider’s table.
If one prefix needs different scopes in the same invocation, pass
the full names in separate rows.

A [direct Core call](../tests/migration/direct_operand.vive491) lists its
places immediately after the target. Migration drops the optional `with`
marker and inserts `-` when the old marker explicitly supplied no places.
The same rule applies to `call.isolated`, `call.permit[…]` and `tail`.

For a [Surface worker call](../tests/migration/worker_operand.vive491),
the draft's resolved operands determine whether the first `with` is a
marker. Migration keeps the actual places, including one named `with`,
and writes `invoke stop()?` for `invoke stop with?`. If a family supplies
the marker through an input, remove it at the call site and rerun
migration. An unselected arm can leave a shorthand call such as
`bump(n,out)?` unresolved. Even in `permit[] invoke stop with?`,
the draft must decide whether `with` names a place.
If migration asks you to select a statement, instantiate the family or
change the static condition so the draft can resolve that worker’s places.
Migrate that instance, then restore the intended selection.

A fragment can forward different inputs through `..` depending on the
worker it selects. In [Relay](../tests/migration/workers.vive491),
two calls in `main` expand the same `Extra` fragment. The first
local `extra` worker takes no arguments. The second reads `y` and
a branch-local `delta`. Migration gives both fragments a place input
for `score` and syntax inputs for the worker and its argument names.
The first call can still precede the declaration of `y`. In the second
call, `Relay` also copies `marker` into a scalar named `match` and
into `stamp.value`. Only the selected static arm needs these three
branch-local places. Migration passes their names as syntax and
quotes `match` in the fragment header and the assignment.

A [total fork](../tests/migration/fork_operand.vive491) lists the left
worker’s cut after both targets. Migration rewrites the draft’s
`fork bump keep with with -> next next` as `fork bump keep with -> next next`.
The remaining `with` names the place passed to `bump`. Only `->` ends the
fork cut, so `else` can also name a place.
The separators in `dispatch` and `match call` stay intact.

For a [named frame](../tests/migration/named_frame.vive491), the patch
writes `pub frame` to preserve the draft’s visibility, indents `expose`
and `state` under the header and removes the closing `end`. If a sibling
module supplies `%Counter.ready`, migration selects `Counter` from the
defining file and keeps `.ready` on the worker’s signature. A
[frame operand](../tests/migration/frame_operand.vive491) always passed every
slot. Migration removes the operand suffix, including in literal calls in
skipped arms. Entry and exit declarations keep their states. It marks
[bare fields](../tests/migration/spare_frame.vive491) with `:vacant`
to keep their positions without assigning a type. When a family supplies
a frame or [literal table](../tests/migration/numeric_tables.vive491)
delimiter, migrate a caller that instantiates it. Migration follows the expanded
delimiters, so a parameter named `proc` or `end` can supply a table cell.
In a skipped branch, migration tests the enclosing arguments, stored rows
and the first element of each nonempty range against the nested predicates.
If the predicates leave the choice of row unresolved, migration looks for
both delimiters under one set of bindings. If the declaration kind or
closing line is ambiguous, the tool leaves the files untouched. Supply a
caller that selects the branch.

In the table example, the skipped function’s name comes from a stored row.
Its `private {reader}` shorthand becomes a file-local `fn {reader}`.
The input keeps its `= 0` default and the expression body begins with `=>`.

Keep `end` on a raw procedure or assembly block. In this
[generated layout](../tests/migration/inherited_frame.vive491),
the [worker](../tests/migration/inherited_worker.vive491) now imports
`Counter` from the file that declared it. The worker can still edit
`n` while `tag` stays private. Remove `pub` for a file-local layout.
The checked slot identifies the provider when dependencies use the
same name. For example, a file using `%Vector` selects `std.sequence`
and one using `Vector<word>` selects `std.owned_vector`.
A package signature can show `%helper.meter.Counter.ready` where the
source uses `%Counter.ready`. Migration checks the provider and the
state on entry and both exits. For each published worker, it also
compares the declaring file, frame and position of each frame field.
This distinguishes a re-export from a new local declaration with the
same name and layout.

When a frame adjoined a staged word, the draft expanded its fields
before reading the arrow. In the [two-layout example](../tests/migration/frame_stages.vive491),
`%Pair, =>, %Output` supplied `x, y => y`. The first field passes
directly. The second uses a private word and writes back on success.
The patch passes those field names to the fragment and uses `static if`
when its calls need different numbers of operands. When the call controls
an `if` or `while`, each branch keeps the complete conditional or loop.

If a worker, type or catalog already uses `Counter`, migration can
import a frame as `Counter_frame` and use `%Counter_frame.ready`.
A call that passes the frame’s storage uses `invoke bump(%Counter_frame)?`.
The same rule applies to labeled operands such as
`invoke bump(n: %Counter_frame)?`. A braced `fn hold(%Counter.ready)`
becomes `proc hold(%Counter_frame.ready)` and keeps its declared state.
If a fragment makes that call, its caller passes the whole storage
operand as a syntax input, for example `expand Bump %Counter_frame`.
If it becomes a static table cell, backticks group it as one symbol.
A remainder such as `17 % Counter` keeps its original divisor even
when it shares a line with the call.
A private worker import can use `Counter_call`. A family can take
the selected frame name as an additional input. If a module publishes
two declarations under the same name, rename one and update its uses
before migrating.

In an [indented procedure with exit masks](../tests/migration/physical_exits.vive491),
the patch assigns the selected slots together, then writes `return` or
`fail`. It uses the draft compiler’s destination for each positional value.
Raw instruction blocks keep `return ok` and `return err`.
Some draft commas let a type or mode extend to another name. The patch
keeps `low? high?:word` together if both slots were words. It writes
`val x:word, shift:word` when the draft copied `x` and updated `shift`
in place. An empty entry or exit mask written as `(-)` becomes `()`. In an indented
header, the draft's read-only mode becomes `view`. A literal name such as
`read` before another input gets backticks. Raw Core keeps `read`.

If a standalone draft caller needed a provider on the command line, select that same file with `./vive migrate client.vive --core-library provider.vive`. Repeat `--core-library` for additional providers. A file reached again through a sibling import keeps the provider selection of the original caller. An imported draft value module inherits the provider selection of its entry file. When another file defines the selected operation or owner, the patch imports that file into the module that uses it. The patch preserves the concrete resource type and includes edits to local provider files. Package manifests already select their providers.

A static row can select an SDK operation and pass it to a fragment in
another file. For [both vector steps](../tests/migration/iterator_steps.vive491),
migration changes [the fragment](../tests/migration/iterator_read.vive491)
to `worker<word>(root, edit cursor)?`. The vector is shared and the
cursor advances. When [a row selects different argument modes](../tests/migration/trim_workers.vive491),
the patch can use `trim(..)?` if each call passes the required places by
their parameter names. Otherwise the tool asks you to write separate calls.

Bound collection operations keep their original provider and type arguments.
If two resources both store word vectors, each gets its own nominal type.
When the selected finalizer is the SDK’s `vector_drop<word>`, the type
becomes an opaque mobile record. A reader borrows it as `&Vector`, so
a C caller can lend the owner to the reader and edit or release it later.
A local finalizer with the same spelling keeps its own cleanup procedure.
A resource named `Bytes` keeps its provider’s identity in a `Result` payload
and at the call that settles it.
The generated opener wraps the storage, edits use the wrapped field and
the closer transfers it back to the original finalizer. If a scalar
conversion refuses during an edit, the caller still holds the owner and
settles it through that finalizer.

For a [caller with a scoped owner](../tests/migration/permit.vive491), the draft checker identifies which [provider slot](../tests/migration/permit-provider.vive491) holds the owner and which holds the error on each exit. The [importing client](../tests/migration/permit-relay.vive491) can still name the public owner and transfer it to a helper. Specialized bindings keep their type arguments even when the SDK operation changes name. A binding to `deque_len_ref[word]` now invokes `deque_len<word>` through the selected SDK provider. The patch settles live owners in reverse order. `keep` preserves the earlier error. `replace` uses the finalizer’s error if it refuses. Check acquisition failure, early return and explicit release, including a failing finalizer. The tool requests review for provider mappings it cannot express.

For a provider that returns a stored variant, the patch matches its tag by
name and constructs the declared alternative. In the
[draft delivery example](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/context/owner-origin/source.vive),
`Refused(box)` returns the box even though the provider declares the tags
in reverse order. Refusal of the provider call itself publishes no tag.
If a payload check fails, the wrapper settles the owners in that alternative.

A provider that stores `BTreeSetReplace<K>` keeps its three-way result
in a sealed variant in a new sibling file, usually `btree_set_result.vive`.
Readers import the same type, including through package dependencies.
The migration adds the module to the first package that needs it and
adds a direct dependency for other packages that use the result.
If the package name contains characters outside Vive identifiers, the
source uses an alias. For example, `bar_me.btree_set_result` can
refer to the package named `barème` in the manifest.
The generated helper calls `btree_set_replace`
and maps `None` to `Inserted` and `Some(old)` to `Displaced(old)`.
If the tree refuses the insertion, `Refused` carries the offered key.
The [draft client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/variant-results/client.vive)
can still distinguish a refusal from an insertion.

If a `proc` branches to `set_replace_result` as the sole reader of a
local `HashSetReturned<K>`, the patch combines the two calls. The
[hash set example](../core/bench/hash-set-replace/probe.vive) uses
`match call` to branch on `None` for insertion and `Some` for displacement.
On refusal, the caller keeps the offered key. If the draft used a separate
place for that key, the refusal branch moves it there.

If a caller forwards the hash set result to another worker, a new
sibling module keeps the opaque `HashSetReturned<K>` record and its
`set_replace_result` reader. Insertion still takes the success exit.
On the other exit the reader returns the displaced key on success or
the offered key on refusal. The module owns the record fields even
when another package receives the result.

A private lookup that lends a word returns `&word` anchored to its
parent. The [draft vector lookup](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/resident-word-loans/candidate.vive)
becomes `match try at(&vec, index)`. The `ok(cell)` arm copies the
value before the caller replaces the item. The `err` arm receives
the original miss code.

The [draft deque client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/composition/deque_helpers.vive)
holds two iterators on one queue. The patch binds a view of the queue
once, opens both iterators against that view and passes it to each
helper. An input such as `edit it:d.Iter@queue` names the view it
belongs to. The `using` bindings close both iterators before the
caller regains edit access, including on an early return.

When a record contains an owner, construction moves the owned fields.
`unpack` consumes the record and gives each field a name. If an
operation refuses while the caller holds a record or a stored result,
the generated `on fail` arm opens the active alternative and settles
its owned fields in reverse declaration order. For example, the
[draft stored-result caller](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/records/owned-wrappers/result-stored/source.vive)
owns a vector only in `Ok(bundle)`. Narrowing before the match must
settle that vector on failure. The `Err` arm has no owner to settle.

The [buffer example](../tests/migration/buffer.vive491) gives a growable buffer a nominal resource type. Its checked bindings borrow, edit or unpack the backing inside the defining module. For a wrapper that turns the two physical exits into `Ok` and `Err`, migration omits the error arm if the draft checker establishes that the provider cannot refuse. For example, `length` still checks the returned size against `Small`. The [caller](../tests/migration/buffer-relay.vive491) evaluates checked value arguments in written order before transferring the owner. If an argument refuses, the caller still settles the owner. After transfer, the helper settles it. In `total(before, p.finish(x, word(Limit(n))))`, migration saves `before`, evaluates the limit while the caller still owns `x` and passes the stored reply from `finish` to `total`. If a private terminal must run in a caller, migration looks for a public helper with the same owner type and checked provider mapping. Otherwise it requests review.

In the [draft pair caller](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/composition/entry.vive),
`finishPair(pack(first,second,n), n + 1)` constructs the pair first.
If the addition refuses, the caller opens the pair and settles its
owners. On success it moves the pair into `finishPair`. A provider
that borrows a scalar gets a reference to the converted word.

The buffer example’s `advance` function transfers a ticket to a provider.
Success returns a new owner. Refusal returns the original ticket and a
bounded error code. Migration takes each field from its checked exit slot
and checks the code before moving the ticket. If the check fails, it
settles the ticket. A record or variant that contains an owner cannot
derive `copy` or `forget`.

## What to look for in the patch

| Draft behavior | What the 1.0 caller should see |
| --- | --- |
| [A local binding or cleanup ended at `or return`](../tests/migration/bindings.vive491) | The patch keeps a common handler ahead of every initializer in `scope` or in the original conditional arm. A refusal that returned from an [indexed editor](../tests/migration/fragment_bindings.vive491) becomes `on fail yield`. To let later statements use the successful binding, write `x := step()? or return value` directly in the enclosing block. |
| [A draft declaration started mid-line or after spaces](../tests/migration/braced.vive491) | Start the declaration in column 1. Keep a preceding block comment on the previous line. |
| [A pair of braces opened a local scope](../tests/migration/braced.vive491) | Indent the body under `scope`. Inner names and cleanup actions end there. Writes to outer places survive. |
| [A block used indentation and braces](../tests/migration/conditions.vive491) | Keep the indentation. The patch removes matching block delimiters from observed branches and local functions. Interpolation such as `empty{suffix}` keeps its braces. |
| [Braced values](../tests/migration/values.vive491) | Functions named `frame` and `table` keep their names under `fn`. Private `word` and `u8` become `word_fn` and `u8_fn`. Their calls still run those workers. A bare `return;` refuses with `fail`. A stored `Result` projection becomes a match. Earlier arguments run first, and `&&` and `||` inspect the right operand only when needed. A copyable named result remains available for later reads. |
| Mixed package calls | A shared declaration keeps its nominal parameter and result types. When a physical body implements a mapped variant, a helper retains the original slots and `match try` constructs the declared tag and payload on each exit. For a physical call of a value body, a helper converts between the slot and value types. A native export selects the helper when the C caller needs the original slots. |
| [Scalar places in result calls](../tests/migration/scalar_places.vive491) | Draft 491 could pass the original scalar to an editable physical slot depending on its type and how the call inferred that type. Migration writes `edit x` where it passed the mutable place. An unmarked scalar supplies a value. Separate expansions if the draft copied in some and edited in others. |
| Window arguments in value calls | In `read_at(input[first..last], later(mode)?)`, migration evaluates the bounds in order and checks them before `later` runs. For an editable byte window, the loan starts at the call so `later` can still edit the same buffer. Earlier edits survive refusal. |
| Value forwarders | A declaration such as `pub fixed = a.encode(right: 0, left: 1)` becomes a function over the remaining inputs. Its call forwards shared names with `..` and lists fixed arguments and explicit moves in the target’s declaration order. |
| Record fields | Destructuring evaluates the record once, even when every field is ignored. The named bindings read their fields from this snapshot. |
| [Pattern bindings](../tests/migration/patterns.vive491) | The patch matches a stored value or tests its tag when all fields are ignored. On a miss, the old `else` runs before the new names enter scope. Repeated matches can read the original copyable value. |
| Package variants | When a value body implements a mapped interface, its callers match the stored variant. The patch keeps the public launch grant and selects `result` in the package's standard modules when needed. A native export of a mapped value selects a wrapper that returns the success slots in order and refuses the other edge. |
| [A namespace prefix selected a different procedure](../tests/migration/namespace_targets.vive491) | Migration writes the worker’s full name when a short call would change targets. An unambiguous sibling can stay short when a family repeats. For `via`, a family or loop can take an extra input to retain the callback chosen at each use. A conflicting private worker gets a fresh name. An explicit selection preserves a public worker’s exported name. |
| [Repeated type or arithmetic defaults](../tests/migration/policies.vive491) | Each indented `namespace` group keeps its procedure prefix, place types and arithmetic. A draft `defaults ..Family` carries the type from its leading defaults row into the caller. If `instantiate` or a top-level `static for` supplied places or modes, the patch writes the selected declarations in the caller so later procedures keep their types and permissions. Dedenting restores the enclosing defaults. |
| Count loops and byte stores | The loop converts a named numeric bound to `word` and gives the index its original type inside the body. An octet store converts a named numeric value to `word` and still refuses a value above 255. |
| [Scoped work](../tests/migration/scopes.vive491) | An explicit `foreground` preserves work on the caller’s thread. The patch binds each joined result with `await` before a calculation can refuse. The `else` arm returns the declared launch error. A worker refusal takes precedence over a nested launch denial and propagates after the join. |
| [Caller-selected signature](../tests/migration/signature_names.vive491) | An imported family or fragment could use a private signature from the caller. Migration passes the complete selected name as a syntax argument through nested expansions. In `Read`, the default arm assembles `read_Args` as `read_{prefix}{suffix}`. The other arm writes the name literally. Both calls and the `{stem}{suffix}` callback passed to `CheckWorker` select the local worker. It shadows the file’s `read_Args`, which returns 77. The `Arg{suffix}` input selects the caller’s `Args` with default 7. The provider’s default is 3. `Reader` generates two procedures. They start with a literal list, then read `Pages` and `Counts` in opposite orders, doubling the running total before adding each worker’s result. Only the imported `Page` binds `fee`. With 40 as input, `read_before0` returns 46 and `read_before1` returns 85. Once the caller declares both groups, `read_after0` and `read_after1` each return 440. Exercise each imported template you depend on. |
| [Record fields and input signatures](../tests/migration/openings.vive491) | After expanding statement fragments, migration chooses `row(..):Cell` to open record fields or `..row:Cell` to splice a signature. When one family used both, its worker gets `{pattern}:Cell` and each `instantiate` supplies `row(..)` or `..row`. |
| A type parameter and a concrete receiver had the same name | If upgrade cannot infer the associated type, supply it at the call. For example, `Read.get<P,u16>(item)?` asks a generic receiver `P` for a `u16`. |
| [Dotted slice types](../tests/migration/slice_types.vive491) | Write `Row[]` for a slice in a function, physical procedure, method or `locals` row. For a layout query, use `sizeof<word[]>()` or the Core instruction `type.size n slice<word>`. A draft host field `rows:slice.Row` borrowed rows. In a procedure, `slice.Row` could instead name an imported record. The tool keeps that qualifier and calls such as `slice.len`. |
| [Types in a shared signature](../tests/migration/shared_roles.vive491) | Migration makes the widths and permissions chosen by draft callers explicit. When they differ, it names the local layouts, including nested groups. A family receives the chosen signature as an argument. Here `narrow` uses `Offset` and `calc` selects `Offset1` with `edit tally:word`. In a package, inspect a private role with `vive signature ROOT --entry 'file.vive#worker'`. |
| [A type parameter replaced an earlier type](../tests/migration/captured_roles.vive491) | Migration puts affected annotations beside the parameter and qualifies types from other files as needed. When an imported group uses a type the caller never names, the signature can show the import path, such as `types.fields.Code`. Migration follows that path to the file that supplied the draft type. With `types Tag: Code`, one group can spell the type `Code` and another `TagCode`. The command checks both against the same declaration. Here `narrow` keeps the declared `T = u16`, and `wide<T:key>` uses its own `T`. The patch keeps the dotted labels of `..item:Field` by declaring a local group with an explicit `<T>`. Its other fields can still use the declaring file’s `Flags`. |
| [A type in a shared declaration came from the consumer](../tests/migration/shared_variables.vive491) | Migration writes `signature Inputs<T>(x:T)` and `places<T> y:T`. Both take their type from `sum<T>`. The [imported family](../tests/migration/shared_contract.vive491) keeps the `cold` hint and the result name `size` on `measure<T>`. The unused public group declares its own parameter. Adding a type named `T` later leaves the three widths unchanged. |
| [Grouped refusal outputs](../tests/migration/refusal_types.vive491) | In `! stamp code bit:u8`, a draft could take the width of `code` from `places`. The patch writes `! stamp, code:T, bit:u8` and supplies `u8` and `u16` to the two family instances. |
| [Shared signature](../tests/migration/shared_exits.vive491) | An anonymous result follows the signature name, as in `fn echo:Input:T`. If the signature already supplies the result, keep `fn echo:Echo`. |
| [Vacant slots](../tests/migration/vacant_slots.vive491) | The patch marks each vacant name, so `?low high` becomes `low? high?`. Slot order and both exits stay the same. |
| [A physical procedure enclosed a Surface block](../tests/migration/embedded.vive491) | Indent the statements under a `[checked]` header to preserve refusal even in a wrapping module. A fresh word result with retained value inputs can use `fn`. A `surface -> place` return writes that place on success. A `surface frame` block keeps the original slots on each exit. |
| A function was public by default | An explicit `pub fn`, or `pub proc` for a physical frame. A private helper stays private. |
| [Named wire layouts](../tests/migration/schemas.vive491) | `pub packed Name` retains the original field names, byte offsets and encodings. Draft `private packed` layouts were visible to importers. Remove `pub` to make a layout local. |
| [Named instruction operands](../core/spec/examples/named-byte-fields.vive) | The draft shared `bytefields` across loaded files. Migration publishes the layout and selects it in callers that use its fields or `.extent`, including package dependencies. |
| [Literal tables](../tests/migration/numeric_tables.vive491) | The draft expansion identifies the header, visibility and closing row, even when a template supplies them. Remove the closing marker, align the rows and write packed cells as `be"..."`. Keep each row intact because an `offsets` table records its endpoint. |
| [Touching template inputs](../tests/migration/compact_inputs.vive491) | Put a space between consecutive bare arguments where the draft reader separated them. A place followed by a grouped expression or a byte literal stays a separate argument. |
| [Standard sort and search families](../tests/migration/ordered.vive491) | Use the checked row type as the second input to `StableRadixRows`. Its generated sorter calls the editable input `rows`. For [`OrderedBound`](../core/std/README.md#collection-algorithms), pass the container type and its element parameter after the storage expression, e.g. `&slots<T> T`. The default pair is `T[] T`. The worker reads the container and key. |
| A code family or static table supplied names to other files | Add `pub` to publish the declaration, lookups and offsets. Replace `private table` with `table`. |
| [Owner instructions and word slice equality](../tests/migration/storage_verbs.vive491) | Use `owner.new`, `owner.grow`, `owner.load` and `owner.store` for `alloc`, `grow`, `load` and `store`. Use `slice.equal` for `slice.eq_words`. The tool rewrites the selected instruction, preserving labels, places, worker calls and the operations inside `views`. |
| [A storage selector also named a caller place](../tests/migration/storage_selectors.vive491) | `read.place(dst, row, cost, tag)` selects the nested field. The tool adds `place tag` because `add(dst, dst, tag)` reads that slot. Neither caller needs to pass `cost`. |
| [A hyphenated place in a storage instruction](../tests/migration/storage_inputs.vive491) | The draft joined `left-right` into one operand. The tool puts backticks around the bound name in a parenthesized instruction and carries it through fragments. Ordinary subtraction stays unchanged. |
| [A bound place shared a Boolean literal’s spelling](../tests/migration/names.vive491) | The tool quotes the place in declarations, fragment inputs and reads. In the [declaration example](../tests/migration/policies.vive491), `Seed` supplies the name `true` and `Wide` defaults its parameter name to `false`. Migration quotes both names, including the copy in the caller. The `static for` row uses `Pair . len` as both an array width and a value. Migration writes `Pair::*.len` for both and gives the place its own column to keep the Boolean test on `false`. The last operand of `bool-set(flag, true)` stays a literal. |
| [A worker and a type shared a name](../tests/migration/names.vive491) | Migration keeps the chosen call by renaming a private function or closure, qualifying a namespace member or selecting the imported type under a fresh alias. The example keeps `Tick` as a byte type. Its closure `Step_fn` still measures `sizeof<Step>()` using the private alias. The private alias `Span` becomes `Span_type`, so `Span(t)?` keeps calling the public worker. A private helper’s floating-point parameter gets a fresh name so `Digit` still calls the public worker. `CheckDigit` reads the renamed parameter in one static row and `u8` in the next. In `TickSize`, the same operand reads the generic parameter in `generic_size` and the byte type in `nominal_size`. Keep both choices when simplifying the added inputs. If two exports compete, or an export names a primitive conversion, choose a new public name and update its clients. |
| A local caller supplied the input type of a private helper | The type `:word` follows the last name in each inferred input group. An existing lexical type or shared signature still applies. |
| [A typed expression called a procedure named like a variant case](../tests/migration/case_calls.vive491) | The patch quotes the procedure if its name is also a case of the receiving type. For `Report`, `` `Value`(2)? `` calls the helper and `Report.Value(2)` constructs the case. Arguments stay in their original branch. In the [imported fragments](../tests/migration/case_worker.vive491), `Va{Tail}` and the input `worker` each select the `Value` procedure in one call and the `Valid` case in another. The provider’s private worker becomes `Valid_fn` so the caller can still infer the case in `Valid(3)?`. |
| [A place shared a variant’s name](../tests/migration/case_calls.vive491) | In the [imported fragment](../tests/migration/case_worker.vive491), `Report.Valid(7)` calls a closure in `selected` and constructs the case in `hidden`. The patch passes the receiver and member separately. Both `view := &Report_fn` and `Reader.Valid(&Report_fn, 1)` borrow the renamed closure. A fresh alias, `type Report_case = Report`, names the constructor. The same rule applies to `type Total = Sum<word>`. Opening `methods Plus as Plus_method` keeps `Total.Plus_method(1)` a call on the word place. |
| [An imported family used a local closure as a default](../tests/migration/case_worker.vive491) | `Probe` declares a closure inside each generated procedure. The patch passes `` `Make` `` for the default `target=Make` so the [caller](../tests/migration/case_calls.vive491) keeps that local binding. |
| A single output could be a label or a type | `):word` for an unnamed word. `-> count:word` for a result called `count`. `! writer` returns a taken writer on refusal. |
| [Several initializers in one `let`](../tests/migration/braced.vive491) | Each initializer gets a `:=` binding in declaration order. Vacant places keep `let`. |
| [Output shared by branches of a fragment](../tests/migration/bindings.vive491) | In `Adjust`, one arm receives `fee` from `invoke charge` and the other computes it. Declare `let fee:word` in the fragment before the branch. The addition after the branch sees either value. Each expansion still owns its own slot. In [the nested `Select` example](../tests/migration/integer_rows.vive491), the caller supplies the slot name. Its static row supplies the corresponding declaration type. |
| [Labels or semicolons joined statements on one line](../tests/migration/bindings.vive491) | End each label at the colon. Put each statement on its own line. If the draft used `if n == 0 then first := 6; extra = first`, indent both statements under `if n == 0`. This keeps `first` in scope and skips both statements when `n` is nonzero. |
| A first write created procedure-wide storage | `:=` for a new local or a vacant `let` outside the branches that initialize it. Later writes use `=`. If a new binding shadows the slot in the function body, the patch puts the body under `scope`. Its initializer can still read the previous value. |
| An indexed name distinguished a pair of comparisons from a generic call | Attach type arguments to the callee, as in `pick<u16[2],word>(rows,n)`. Put a space before `<` in `both(n < rows[0], n > (1))`. |
| [An inline condition selected a whole tuple](../tests/migration/tuple_choices.vive491) | A Boolean `match` selects the row. A call tested by `if try` or `if !try` keeps a separate assignment on each exit. |
| Layout selected a return or inline call | An explicit `return` or local `yield` at the original transfer. A physical call uses `invoke`. |
| A [spaced call](../tests/migration/tuples.vive491) ended in `.. ?` and wrote named results | Bind the results of the parenthesized call explicitly. For fresh places, `pair .. ?` becomes `low, high := pair(..)?`. If any place already exists or is shared across branches, the tool declares [fresh results](../tests/migration/mixed_tuples.vive491) with their draft types and updates the tuple with `=`. |
| A [procedure shared a Core instruction name](../tests/migration/instruction_names.vive491) | The tool uses the selected namespace member’s full name, such as `adjust_sub`. It quotes a conflicting bare target such as `` `set`(x, 2) `` and removes quotes when the draft used the primitive. |
| An [imported procedure](../tests/migration/instruction_exports.vive491) shared the spelling of `buffer.take`, `slots.take`, `compact.next`, `compact.next_back`, `compact.last`, an allocation, a packed operation or a scalar bit constructor | The tool quotes the alias even when the call starts a `=>` body. Examples include `` `owner`.new(n)? ``, `` `buffer`.init<word>(n)? ``, `` `compact`.next(12)? ``, `` `lane`.avg(a, b, 8)? `` or `` `f32`.from_bits(n)? ``. Inside the [provider](../tests/migration/ops.vive491), a call to its own method keeps the local declaration’s name. |
| A frame [calls a worker or assigns to a place named `method`](../tests/migration/method_place.vive491) | Keep the name. The tool uses declaration scope to distinguish these statements from a method header. |
| A [method on a place named `lane`](../tests/migration/packed_receiver.vive491) shared a packed operation's name | The tool quotes the receiver where the draft called its method, as in `` `lane`.avg(a, b, 8) ``. It keeps `lane.avg(a, b, 8)` where the draft computed the packed average. |
| An empty frame call or parallel arm selected the first caller slots | Pass those places in order, or use `..` when the names agree. `()` now supplies no places. |
| [A call copied an array or record field](../tests/migration/field_reads.vive491) | The patch saves each copied field before later edits, even when arguments share a group such as `rows.len rows.capacity`. A [method receiver](../tests/migration/receivers.vive491) counts as the first input. For `..box`, saved fields become named overrides in declaration order. The patch also preserves earlier reads of variant tags, buffer lengths and capacities, and bare fields passed to reference parameters. Byte and typed views still see edits to their elements. |
| A frame read an input after an argument edited it | The required reads and edits are ordered explicitly. Check the caller's storage on refusal as well as success. |
| [A worker test in a loop](../tests/migration/call_loop.vive491) | Migration evaluates saved operands and selection checks inside `while true`, including after `continue`. A failed selection or a worker refusal breaks a `while try` loop. With `while !try`, either refusal runs the body and success breaks the loop. Failure while evaluating an argument still follows the caller’s handler. |
| [An indexed receiver read a field before a later edit](../tests/migration/residents.vive491) | In `run`, when `key` is `right`, the caller saves `tally.left` as 7 before `reset`, so the worker stores 8. When `key` is `left`, the reset runs first and the worker stores 1. Either reset runs even if the item is missing. In the full call on `dense[0]`, the draft read `tally.left` after the reset. Migration keeps that read at the call. In `spread`, the receiver test checks the view length after the reset. The `invoke ...?` call reads the new `k` and propagates a missing item after the reset. In both `action` loops, `..` supplies `left` in the selected worker’s argument order even when `reverse` gives it a default. |
| [A tested call computed an index or value](../tests/migration/residents.vive491) | In `run`, the index of `dense[j]` is saved before `reset(edit j)` runs in the next operand. Each computed index converts to a nonnegative `word` before the caller tests availability. In `negative`, the failed conversion refuses the caller even though the first item is missing. In `overflow`, the caller saves `255 + 1` as a `u8` before checking the slot. The addition still overflows when the slot is empty. |
| [A tested call used indexed places](../tests/migration/residents.vive491) | In `run`, binding `pending` resets `previous` before `a` captures its index. The two field names `x` and `y` still select one row after `previous` changes. The check for `a` uses the outer `dense` even where an inner array has the same name. |
| A tested call handled a missing item or invalid window locally | The caller checks bounds or occupancy before entering the test. [Fixed windows](../tests/migration/window_limits.vive491) on one input share a length check when their ends fit in a word. In [this example](../tests/migration/residents.vive491), the caller saves an index, evaluates the argument that resets it, then checks the dense array and sparse slot at the saved index. If the slot is missing, reading `xs[i]` fails the caller before the `increment` test. Both `readback` and `forwarded` read that slot, the latter through a place alias supplied by `..`. In `route`, `increment` edits a field and refuses. The `else if` calls `increment` or `reversed`, which edit different operands. Four edits leave `table[0][0]` at 5 before the read at row 2 fails. For [nested slots](../tests/migration/nested_residents.vive491), borrow the parent to test the child. A missing item takes the same `else` arm as a refusal after entry. For [a call with two labels](../tests/migration/branch_selection.vive491), both refusals go to the second label. When the tool requests review, preserve earlier argument edits and settle any offers the callee never received. |
| A local filled a defaulted argument through `..` | An explicit override preserves the old argument. In [`Batch`](../tests/migration/default_places.vive491), `bonus` comes from the caller and `fee` takes the callee's default. The fragment needs no `fee` input. |
| A loop visited several collections | For [indented](../tests/migration/paired_loop.vive491) and [braced](../tests/migration/paired_braces.vive491) loops, the patch adds `over ..left.len` for the first input `left` and repeats each inherited `set` or `place` marker. A short later input can still refuse after earlier edits. Omit `over` to require equal lengths before the first visit. |
| A caller used `slice_join_words` | Use `slice_join_copy(rows, sep)?`. Both slices are shared. The clone cursors also accept shared slices. |
| A caller used `vector_read_word` or `vector_replace_word` | Use `vector_copy_at` or `vector_replace` with the same arguments. Both accept copyable elements. |
| A caller used `vector_resize_words`, `deque_resize_words` or `vector_resize_to` | Use `vector_resize_copy` or `deque_resize_copy` for geometric growth. Use `vector_resize_exact` for the exact allocation policy of `vector_resize_to`. All three preserve spare capacity. |
| [A caller used `slice_to_vec_word` or `slice_repeat_word`](../tests/migration/sequence_copy.vive491) | Use [`vector_from_slice(src, copies)?`](../core/std/owned-vector.md#copy-a-typed-slice). Omit `copies` for one copy. In a physical call, pass the count before the vacant destination. |
| [A declaration shared a built-in value name](../tests/migration/value_operations.vive491) | The migration keeps an operation such as `min(a,b)` unquoted. It quotes the declaration as `` `min`(a,b) ``, including when a static row or fragment supplies the name. If a generated name is ambiguous, pass each selection explicitly. |
| [An omitted place argument](../tests/migration/default_places.vive491) | In the draft, `expand Add 3` read the caller’s `bonus` and updated `total`. In the same fragment, `expand Add 7 .. total` used the arguments passed to `Batch`. Migration supplies the places explicitly on the first call and keeps the forwarded arguments on the second. `total` ends at 18 and `other` at 26. |
| [A call used an instruction name or a rebound worker](../tests/migration/instruction_workers.vive491) | The `sub .. ?` call inside `Filter` becomes `Filter_sub .. ?`. Each row of `Work` carries the worker chosen before and after the optional closure. `Pick` gets the complete name for `{stem}y`. In `Score` the two `min` rows select a closure and an import. The [provider](../tests/migration/typed_workers.vive491) keeps its own call to `Select_min` and receives the caller’s choice of `max` at each expansion. In `typed`, one row supplies `Select_pick<word,u16>` before shadowing `pick`. The example returns 56. |
| [Overlapping call selections](../tests/migration/wildcard_calls.vive491) | `calls A: step Fields` takes precedence over `calls B: *`. After `types B: *`, the size query uses `sizeof<step_type>()`, the ordinal uses `Bstep::One` and the field loop uses `Fields_type(..)`. The declaration of `seed` in `namespace B` keeps its short name. Callers outside that namespace use `B_seed`. |
| [An abbreviated worker name](../tests/migration/selected_aliases.vive491) | After `calls Route: min step`, a closure or static row could bind the same short name. The patch calls `Route_step` first and the local `step` later. The `Late` fragment receives a separate `min_worker` for the call before it defines `min`. Inside `Relay`, the value `min=2` and the worker passed to `Read` are distinct inputs. The final loop calls `plus_five`. |
| [A static row chose a procedure](../tests/migration/selected_calls.vive491) | The [imported fragment](../tests/migration/worker_rows.vive491) uses `pick` as both a code member and a callee. Migration adds a `pick_worker` column, so `Cost::{pick}` keeps the original label. Each caller supplies the table in its own scope. The first expansion calls the file’s `min`. The second calls the local function. Both keep the built-in `max`. The integer operand `u8.max` becomes `255` so adding one still gives `256`. The imported `RowInput` uses a separate syntax input for the selected name. Inside the nested rows, its worker takes the name `left` or `right` and `read_item(..)` still receives the caller’s 21. Outside both rows the worker keeps the name `item` and forwards its own 1. The worker uses the caller’s `Short` and `Long` both directly and through `ReadRow`. With `Short` it reads its own 1. With `Long` it reads the caller’s 40. Migration imports the provider’s codes as `Narrow_fields`, leaving `Narrow` for the caller’s record. The two rows add 10 (1 + 8 + 1) and 58 (40 + 16 + 2) on each path. The default `Named Wide` row adds 42. `ReadPair` precedes the declaration of `Long`. It forwards the prefix of `{C}_read` for the last row, adding 81. The nested rows bind `G` and `K` to the catalog name `Cost` despite their defaults. `{K}::min` adds 8. So `extra` ends at 2 + 2 × 68 + 42 + 81 + 8 = 269. |
| A standalone braced value function trapped on a failed integer operation or conversion | Checked arithmetic keeps the refusal that callers could handle. [Choose `--arithmetic trap`](#distinguish-refusal-from-a-trap) if the numeric failure must fault instead. |
| A braced `domain Octet = u8` used a 64-bit intermediate | `domain Octet = 0..=255` with `Octet(~word(x))` preserves the draft’s calculation and result check. In 1.0, `domain Octet = u8` gives eight-bit operations. |
| An annotation used `ref<T>`, `slice<T>` or `array<T,N>` | Use `&T`, `T[]` or `T[N]` in logical and [physical slots](../core/bench/static-methods/picker.vive), including typed exits. Raw Core layout operands keep `ref<T>`, `slice<T>` or `array<T,N>`. An initialized prefix keeps `array<Rows,prefix>`. The [loan example](../tests/migration/loans.vive491) preserves the loan origin and a separate function called `ref`. |
| A call passed `rows:view<T>` to two readers, and a helper used `save` or `restore` on one input | Repeated readers now share the descriptor’s saved-word stack. If checking reports “shares its auxiliary bank”, bind `other := rows[..]` before `pair(rows, other)?`. The readers then have separate stacks and still share the elements. |
| [Packed lane operations](../tests/migration/lanes.vive491) | Convert nominal operands to full unsigned words, keep the lane width literal and restore the declared result type. |
| [The width of a literal, shift, selection or generic expression changed](../tests/migration/numbers.vive491) | Conversions preserve the draft's calculation width. For example, `u8(word(min(255 +% 1, 2)))` keeps the sum wide and gives 2. Without `word`, the sum wraps at eight bits and gives 0. Check the largest and smallest values your program uses. |
| [Raw numeric encodings](../tests/migration/numbers.vive491) | `.bits` now yields a `word`. Migration writes `u8(1.bits)` where the draft added that literal at eight bits. A direct write that kept the low byte of an integer uses `u8.from_bits(x.bits)`, so 257 still yields 1. |
| [Bit windows](../tests/migration/numbers.vive491) | The draft kept `1.bits[..64]` as a literal. Both `1.bits[..8]` and `1.bits[0,64]` supplied a word. In the `Prefix` family, migration passes the operand type and shift data to each instance so the addition and range check keep their original widths. In `Parity`, the default `x.bits[0]` still reads bit zero. |
| [Numeric layout properties](../tests/migration/numbers.vive491) | Layout properties such as `u8.bit_width` yield a `word`. To keep the draft result of 7, migration writes `u8(255) +% u8(u8.bit_width)`. It follows the same rule for a static binding of the property. |
| [Integer bounds](../tests/migration/numbers.vive491) | `T.min` and `T.max` have type `T`. Migration writes `word(u8.max) +% 1` to keep the draft result of 256. It widens `i8.min` to `i64` before negation. In `rise`, the static step is 1, so adding it to `Scale(70)` still refuses. Check both callers of `Lower` with `i8`. The checked caller handles refusal and returns 4. The wrapping caller returns `i8.min.bits`. |
| [Offsets outside a refined type](../tests/migration/numbers.vive491) | With `type Scale = range<4,70,u8>`, migration writes `Scale(4) + 1.bits` as `Scale(4) + 1` and `1 << Scale(4)` as `Scale(1 << Scale(4))`. Both check the result against the interval. In `Pick`, the tool passes 127 to the signed instance and 255 to the unsigned one. If [a static loop instantiates both](../tests/migration/varying_offset.vive491), the tool adds a column for those literals. |
| [A family uses signed and unsigned inputs](../tests/migration/numbers.vive491) | In `Pick`, the draft evaluated `max(x,0)` at `i8` for a signed byte and at `word` for an unsigned byte. Converting a negative byte to a word before choosing would refuse. Migration passes the calculation type to each family instance and reuses it wherever the same choices occur. Include all callers when migrating the family. |
| [Booleans in arithmetic](../tests/migration/numbers.vive491) | With `flag:bool` set to `true`, the draft computed `u8(255) +% flag` at word width and returned 256. Migration writes `word(flag)` to keep that result. The immediate `u8(255) +% true` still wraps to 0. A bitwise complement uses `~word(flag == true)`. If a refined type excludes a Boolean value, the tool can write the numeric offset as `0` or `1`. |
| [Booleans in static arithmetic](../tests/migration/conditions.vive491) | The draft used 1 for `true` and 0 for `false` inside an integer initializer. In `Mask`, the default predicate contributes 1 and the second caller supplies 2. The patch passes the default as `(if (true && !false) then 1 else 0)` and keeps 2 as a number. |
| [Reading predicate bits](../tests/migration/numbers.vive491) | Read the numeric encoding of a comparison with `word(flag == true).bits`. In `Reading`, the literal 1 kept the sum in `Scale`, so 71 was refused. The default `(!value)` widened the sum to a word. Migration passes `1`, `word(value == 0)` and `value.bits` to the literal, defaulted and signed instances. |
| [Floating-point conversions](../tests/migration/numeric_conversions.vive491) | In draft 491, `word(1.0).bits` returned the bits of the floating-point value. Migration writes `f64(1.0).bits`. For `x:f32 := word(1)`, it writes `f32(1)`. If an alias for a word or float lacked usable type arguments, the patch names the storage type directly. `Bits` receives the caller’s floating-point type. Each static row selects its original worker or the corrected conversion. In new code, use `.bits` on the float for its encoding and `word(x)` for a numeric conversion. |
| [Inferred integer aggregates](../tests/migration/integer_rows.vive491) | With `x:u8`, draft 491 narrowed `[x, u16(n)]?` to bytes. Migration writes `[x, u8(u16(n))]?` to keep that check. In new code, declare `row:u8[2]` for checked narrowing. Without a destination, a list or generic constructor widens typed integer operands to their common type. |
| [A method selected in a family](../tests/migration/typed_workers.vive491) | In `item.op(255 +% 1)?`, the [caller](../tests/migration/instruction_workers.vive491) supplies `pick` or `bump`. Migration resolves those names to `Select_pick<word,u16>` and `Route_bump` and selects both methods in the caller. The first reads the pair `item`. The second edits it. The same choice in `if !try item.op 255 written then fail` uses `invoke` with `item` first and `written` last. In `item.pack<u16>(0)?`, the family input `pack` selects the caller’s `Select_pack`. The type argument stays at the call. |
| [Numeral in a complete frame](../tests/migration/integer_rows.vive491) | Draft 491 stored 256 in a word slot before inferring the call. Migration writes `invoke first<word>(tag,256,implicit)?` and declares `implicit:Mark<u8>` so the next call still uses the byte width. A vacant output such as `given:Mark<u8>` can also constrain a numeral in new code. In `edit.call(marker_size<word>,tags,0,255,edited)?` the type argument follows the editor name. |
| [Qualified interface call](../tests/migration/interface_call.vive491) | In the imported family, `Convert.apply(&x,u8(3))?` uses the [caller’s](../tests/migration/delegation.vive491) interface and the parameter type `Counter`. Migration passes both declarations with `instantiate CheckConvert apply_three Convert Counter`. The fragment’s static loop gets the same interface through `expand Verify counter Convert`. For a counter of 40, `apply_three` returns 43 and `main` returns 42. |
| [Nested constructors in an imported family](../tests/migration/typed_workers.vive491) | The [caller](../tests/migration/instruction_workers.vive491) declares both records in `Packet(Label(n)?)?`. Migration gives the family parameters for both names and supplies them with `instantiate NextLabel next_label Label Packet`. |
| [Contextual fields and inputs](../tests/migration/integer_rows.vive491) | With `x:u8`, the draft inferred `word` for `Entry(if flag then Pair(x,x) else Pair(255,255),255)`. The patch writes `Entry<word>` so the projected value stays eight bytes on both branches. It also writes `size_at<word>(.(x,x),forward(255)?)?` to keep the type the second input supplied to the pair. A typed result gives both `first_item` and `forward` the argument `Reading<word>`. The inner `Layer(Row(...))` inherits it. A typed destination also supplies the argument for `forward(Reading.Empty())`. For `shared_width<T>(a b:T)`, the patch selects the whole `Row<word>`. |
| [Partially typed record inputs](../tests/migration/integer_rows.vive491) | With `x:u8` and `y:u16`, the draft chose `Columns<word,u8>` for `prefer(Columns(x,0),Columns(0,y))`. The [provider](../tests/migration/peer_types.vive491) defines `Columns<B,A>` as `Grid<A,B>`. The patch imports `Grid` when it uses `forward<Grid<u8,word>>` to type an array element. The second field stays eight bytes wide. |
| [Indexing an inferred array](../tests/migration/integer_rows.vive491) | `labeled<T,K>` returns `T`. The patch supplies both arguments in `labeled<Row<Grid<u8,word>>,u16>` so the other element’s second field stays eight bytes wide. With `last:u16` at 65535, `last +% last` still wraps to 65534 before widening. The nested array uses `labeled<array<word,2>,u16>([0,255],y)?`. For `[forward(earlier)?,.(small,0)]`, the patch uses `forward<Flags<f64,f32>>` to retain the alias selected by the draft call. |
| [Constructors that need a type](../tests/migration/integer_rows.vive491) | Both `Mark<f64>` and `Mark<f32>` use `u8`. Inside `prefer<Grid<u8,u8>>`, the patch writes `Flags<f64,f32>(0,small)` to keep the arguments the draft took from the destination. For the variant alias `Flagged<I>`, `Flagged.Empty<f64>()` keeps the destination’s argument. In an inferred array, `Reading.Empty<u8>()` supplies the element type. |
| [A method supplies an inferred array element](../tests/migration/peer_types.vive491) | The [caller](../tests/migration/integer_rows.vive491) uses `source.carry<Grid<u8,word>>(Columns(x,0))?` to keep the second field eight bytes wide. For `calls Source: relay`, the patch imports `Source_relay as relay` and calls `relay<array<word,2>>`. Where an imported fragment needs a compound type from the caller, the patch passes the whole worker, such as `left_item<Container<Grid<u8,word>>>`, as one quoted input. |
| [Applied fields in a constructor](../tests/migration/integer_rows.vive491) | In `Tagged<T>`, the draft unfolded `tag:Mark<T>` to a byte before inferring `value:T` from 255. The patch calls `Tagged<word>` so adding 1 still gives 256. The same static loop selects the ordinary `Raw` record with a byte value, where the addition gives zero. |
| [A float alias erases a type parameter](../tests/migration/float_alias.vive491) | `Label<I>` stores an `f32` for every `I`. Here, passing `tag:Label<f32>` in an array selected `I = f64` in the draft. Migration writes `pick<f64>` so 16777217.0 stays exact. It writes `pick<word>` for the second call so 257 still fits. |
| [Erased type arguments](../tests/migration/integer_rows.vive491) | `Mark<I>` stores a byte. Draft 491 dropped `I` when inferring the fields of `Pair(tag,1)?` and `[tag,1]`. Migration pins `choose<word>` so the argument `255 +% 1` still yields 256. For `first` and `pair_size`, the `u16` input determined the call, but the result retained `Mark<u8>`. Migration selects `first<u16>` and `pair_size<u16>` and declares the result with its draft type. In `CheckStamp`, the known `saved:Stamp<u16>` output determines the call. Migration writes `let marker:Mark<u8>` before `invoke stamp(tag,saved,marker)?`. The next addition at 255 wraps to zero. |
| [Two arguments share an applied alias](../tests/migration/integer_rows.vive491) | Both fields of `Flags<X,I>` store bytes. Neither `Flags(small,0)` nor `Flags(0,large)` identifies both type arguments. The draft chose `Flags<f64,f32>` for the shared input type. The patch writes `prefer<Flags<f64,f32>>`. It gives `right` and `with_witness` the same type argument because `Same<K>` means `K` and `Witness<K>` borrows a `K`. |
| [A borrowed type tag](../tests/migration/integer_rows.vive491) | Both `Mark<f32>` and `Mark<f64>` store a byte. When `loan(small)?` supplies the first field and `large` the second, the draft selects `f64`. Migration writes `Measure<f64>(loan(small)?,large,16777217.0)` so the floating-point field still holds exactly 16,777,217. `Batch<f64>` and `Paired<f64>` keep that width through an array and a nested record. The inner `Pair` stores the two bytes read through the loans. The type of `Sample<f64>` supplies the payload type even when the selected arm is `Reading.Empty()`. |
| [Scalar aliases in a call](../tests/migration/integer_rows.vive491) | For `right<K>(a:Same<K>, b:K)` and `type Same<K> = K`, the draft skipped `tag:Mark<u8>` and inferred `K` from `half:Mark<u16>`. Migration writes `right<Mark<u16>>(tag,half)?` so adding 1 to the result of `choose(chosen,255)?` still gives 256. |
| [Choice inputs](../tests/migration/integer_rows.vive491) | The draft received a choice in an `Offset<word>` slot. One arm selects an element carrying `Offset<u8>`. Both store `i16`. Migration writes `Offset<word>(...)` around the choice so `pick` still returns a word. |
| [Generic operands](../tests/migration/integer_operands.vive491) | With `x:u8`, `x + id(1)?` used to add at word width. Migration writes `x + word(id(1)?)` so the result at 255 is still 256. When `last` selects `word`, the argument `id(true)?` becomes `id(word(true))?`. The patch also preserves the signed width of a conditional arm. For the shared call to `echo(delta)?`, the family receives `word` or `i64` from each instance so both `word.max` and `-1` keep their values. |
| [Checked integer fields and casts](../tests/migration/integer_operands.vive491) | Draft 491 evaluated `id(255)? +% 1` at word width. In a checked byte field, the selected arm becomes `u8(word(id(255)? +% 1))`, which still refuses at 256. An unselected arm never runs. Similarly, `word(i64((if negative then id(-1)? else 0) +% 1))` keeps the addition signed. |
| [A choice copied a borrowed word](../tests/migration/integer_operands.vive491) | In `snapshot`, migration writes `prior:word := if flag then loan(&x)? else loan(&y)?`. The selected arm copies its word before `x` changes. |
| [Aliases and returned loans](../tests/migration/integer_operands.vive491) | The spelling `Ignore<u8>` fixes the first parameter to `u8`. Draft 491 could erase that match while resolving `Echo<U>`. Migration passes the enclosing row’s `Key` to the fragment. Inside the statement loop it writes `pick<word,Key>`. It reads `loan(&byte)?` and the selected arm of the conditional as words. For `Check`, the outer row selects `` `pick<word,u16>` `` or `` `pick<word,u32>` ``. Each enabled inner row calls that procedure or `` `plain` ``. Skipped calls use `_` for the unused syntax argument. The additions at 255 still yield 256. |
| [Generic integer inputs](../tests/migration/integer_peers.vive491) | Draft 491 could use a word destination to specialize `first(255 + 1, u8(n))?`. A typed argument now fixes the width before the destination. Migration writes `word(u8(n))` to preserve the original 256 and the inner conversion. For a single parameter, `first<word>(255 + 1, u8(n))?` also selects that width. |
| [Negative integer inputs](../tests/migration/numbers.vive491) | In `word(1) > -1`, the draft subtracted 1 from zero in a word. Migration writes `word(0 - 1)` for that operand. The subtraction refuses in checked arithmetic and yields `word.max` in wrapping arithmetic. In `word(i64(1) + -1)`, the addition stays signed and returns 0. |
| [A choice inside a template input](../tests/migration/numeric_inputs.vive491) | In `Choose`, one call site selects a positive range or `i8`. Migration adds a type column for the conditional and the sum. Adding 127 twice gives 254 in the word row and wraps to −2 in the signed row. In `Add`, the default reads the earlier input `x` and the local `empty` that the fragment initializes. Migration passes the name `empty` as a syntax input and changes the numeric arm to `word(x)`. The sum still gives 510 for a byte holding 255. In `Write`, the choice between `T.min` and `U.max.bits` uses `i64` in the row that can yield −128 and `word` in the other row. |
| [Numeric template inputs](../tests/migration/numeric_inputs.vive491) | In `Bonus`, adding the default `true` to 127 exceeded the declared range and took the failure path. A stored flag widened the sum to a word and could return 128. Migration passes an operand and a type for the addition, keeping the original input for the failure path. In `Write`, it supplies the subtraction `word(0 - 128)` for the default signed endpoint. For `p >= x || word(x) == 1`, the signed comparison keeps `p` in its declared range. The row for `i8.min` supplies `-128` to the comparison and `i64(-128)` to the checked word conversion. |
| [Integer properties and computed constants in static rows](../tests/migration/static_operands.vive491) | The draft substituted `u8.max` as 255, so adding 1 gave 256. The same operation on a byte place wrapped to 0. Migration keeps the number in the row or passes it to the template. For `static last := T.max - 1`, the outer loop carries 254 alongside `u8` and 126 alongside `i8`. Another column can preserve the place’s separate `.bits` read. If you change a domain or initializer, update the corresponding literals. |
| [A range or named selection spanned lines](../tests/migration/range_header.vive491) | The patch joins breaks outside parentheses and moves any comments before the header. A bracketed table keeps its row layout. |
| [Shifts in static rows](../tests/migration/static_operands.vive491) | The draft used a narrow count to check the result of shifting an immediate. With `Scale = range<4,70,u8>`, shifting 1 left by 4 gives 16, even though `Scale(1)` fails. Migration keeps the conversion around the shift and passes the result type for each row. Shifting the word encoding of a stored byte with value 255 still gives 4080. |
| [Mixed integer types in static rows](../tests/migration/static_operands.vive491) | In `VerifyPair`, the conversion for `T(4) + U(5)` depends on both columns of the caller’s table. Migration passes each row’s operand types to the fragment. A choice can also use `i8` in one row and `i32` in the next. Keep the wider type in the second row so adding 1 to 127 yields 128. |
| A family procedure ended its header with `=>` | Include a caller that instantiates the family so the reader can recover the return type and the final expression. |
| [An imported template used the caller’s declarations](../tests/migration/family_captures.vive491) | The [provider](../tests/migration/catalog.vive491) defines a private `Order`. The caller supplies three members, assigns `B` the value 1 and imports [`Ordinal`](../tests/migration/fallback.vive491). Migration passes `Order` and `Ordinal` into `Build`. The nested call uses `Order::{k}` to select the current loop member, so `read_C` still returns 5. |
| [Two namespaces instantiated the same imported family](../tests/migration/family_siblings.vive491) | A call to the [family’s own worker](../tests/migration/worker_family.vive491) keeps its local name. Nested calls in `Verify` keep the sibling `next`. Since the importing file also declares `expected`, a separate input carries `left_expected` or `right_expected` into `Verify`. Each instance supplies the worker it selected from its caller. |
| [A template selected a caller’s worker](../tests/migration/family_captures.vive491) | The caller and [provider](../tests/migration/catalog.vive491) both define `sample`. Migration passes `SampleRows` to `Collect` and `Fixed`, and `sample` to `Single`. The caller gets 1 and the provider gets 8. For `sam{tail}(0)?` and `Or{suffix}::B`, the first piece carries the scope. The caller’s `Composed` returns 102 and the provider’s returns 16. `RelayPart` calls `Part` twice, once with a default and once with `s{piece}`. Each call adds 311 using the caller’s worker and three-member `Order`. If migration cannot identify the input, pass the whole name. |
| [Another caller kept the provider’s private code family](../tests/migration/fallback.vive491) | `Score` gains `Order=Order`. The first caller supplies its own members. The second supplies `4` and keeps the provider’s remaining defaults. The opaque `Order` stays in the provider’s scope. This avoids an import conflict with the sibling’s public `Order` in a flat package. Named modules also keep their own scopes. Migration can move an independent default that every caller omitted so one `..` still covers saved arguments. If no single gap works, split the template by caller. |
| [A template used a procedure’s type parameter](../tests/migration/parameter_capture.vive491) | In `measure<u16>`, the draft gave `let item:Tag` two bytes even though `Read` could see `Tag = u8`. Pass the parameter as a `syntax` input. In `Sizer`, `SizeInput<T>` supplies the procedure’s binder. Both `Declare` and `Measure` take it from `size`. The patch quotes the argument as `` `T` `` so the family input cannot replace it. Check names assembled in `Make` and `Select` and defaults in `Quote` and `Visit`. Each expansion must keep the type its caller selected. |
| [An index used a place with a reserved name](../tests/migration/keyword_index.vive491) | If `rows[index]` used the value stored in a place named `true`, migration quotes its argument as `` `true` ``. It follows nested template calls and selected array elements back to the written name. If a fragment declared that name for the caller, migration quotes the declaration too. If a default index names a place at one call and a Boolean at another, pass `1` for `true` or `0` for `false` where it means the Boolean, then migrate again. |
| [An input selected a body column](../tests/migration/projected_bindings.vive491) | Declare a static input before defaults that use it. Migration reads supplied keywords and separators and keeps shared place aliases. When an argument or default selects the bare column `n`, migration supplies that binder through a syntax input whose default is `n`. If the column is already braced and a helper reads the enclosing bare name, pass that name separately. These forms keep both values in helper calls and generated identifiers. |
| [A record transfer crossed a static column or family input](../tests/migration/record_range.vive491) | Migration renames a column that would hide a place, or spells out the draft’s fresh unpack destinations. For differing field lists it inserts `let ..row` before a whole `unpack row ..` when all destinations are new. Otherwise, give the family input a distinct name and update its explicit uses. |
| [Bare and braced inputs in a template range](../tests/migration/braced_roles.vive491) | Inside a loop over `item`, the draft forwarded `item` and `{item}` by their exact spelling. Migration writes `expand Add(.., item)` to pass the current row and `expand Put(dst, {item})` to pass the outer input. An additional place follows the explicit input, as in `expand Exact(.., {item}, n)`. If the draft also captured a separate caller place named `item`, rename the braced input to `{selected}` and the column to `selected` before migrating. |
| [A braced argument shared a caller place’s name](../tests/migration/braced_price.vive491) | `{item_arg}` and the dependent default `count` both use 7. The caller’s `item` still holds 5. Passing the prefix `cost` also lets the fragment read the caller’s `cost7`, so it returns 275. |
| [A loop supplied a helper’s omitted input](../tests/migration/select_helper.vive491) | `Read` uses `Left` and `{pair}ft`, where `pair` defaults to `{root}e`. Migration follows the earlier inputs through `Relay`. The first loop assembles `Left` as `L{tail}`. Both loops keep the columns `Left` and `Heft` separate from the inputs `{Left}` and `{Heft}`. The two loops add 36 and 24. Outside the loops the same calls add 22. `Add` receives each ordinal `width`, bringing the total to 85. |
| [A worker assigned a braced name](../tests/migration/worker_assignment.vive491) | The bare `item` reads the outer static 4. The braced assignment supplies 7, and `read(..)?` forwards the worker’s argument 5. The patch gives the static bindings separate names. |
| [A worker input shared the name of a static column](../tests/migration/worker_shadow.vive491) | The patch renames the column. Each call supplies the rows and worker labels checked for `3..(Level.len + extra)`. Update this list if you change the bound. For `Visit(out,item)`, `pass(..)` receives the worker argument (7 or 11). For `Visit(out,alt,3)`, it receives the caller’s `item` (21). In the second loop, the first call keeps the literal label `alt`. The second names that input `low` and then `high`. |
| [An inner row selected a name twice](../tests/migration/nested_operands.vive491) | The draft read `cell` as `amount`, then read `amount` as 3. Migration writes `amount` in that call. In the three calls to the imported [`Sum`](../tests/migration/nested_range.vive491), the draft read `amount` as the range value, the caller’s place (19) and the zero-based position, respectively. The converted loop keeps both supplied labels. A singleton `static expand` inside `2..end` selects the operand for `{cell}`. The caller supplies the protected spelling `` `amount` `` as `forwarded_amount`, so `read(.., amount: forwarded_amount)?` receives 19 each time. In `main`, the bound `Span::*.len + extra` varies by row. Both field reads become `row.hi`. The worker adds 7 to the inner `{item}`. In `AddSelected`, the caller supplies `saved` as syntax. Selecting that name reads the worker’s argument 5. The caller stored 9 in `saved`. The worker’s local `n` and the caller’s `n` in `readKey(n)?` remain separate. |
| [A supplied loop label shadowed an editable input](../tests/migration/nested_range.vive491) | In `Count`, the caller can name either loop binder `steps`. The helper `Step` reads the selected `steps` and forwards the [caller’s place](../tests/migration/nested_operands.vive491) to `{op}(..)`. Migration adds two static arms. Four calls pass `steps: edit forwarded_steps` to `bump`, raising the caller’s value from 19 to 23. Two pass `steps: forwarded_steps` to `current`. The worker `remember` forwards its own 7 when its argument is named `steps`. Otherwise it forwards the caller’s current value. |
| [A nested fragment forwarded a defaulted input](../tests/migration/nested_operands.vive491) | The loop calls `CheckOuter` at a deeper indent. Migration changes its `CheckInputs(count,..)` to `CheckInputs(count,amount)` at the original call. This passes the caller’s 19 even though `CheckInputs` defaults to 97. |
| [A worker inherited a name from a selected signature](../tests/migration/nested_operands.vive491) | Migration passes both `Primary` and `Alternate` into `Inspect`. The worker calls `Both({amount}, forwarded_amount)`. When the loop binds `amount`, the first argument reads the selected `count` (5). The second argument reads the worker’s 7 under `Primary`. Under `Alternate`, the worker has no `amount` input, so the call reads the enclosing 19. |
| [A forwarded input and a static column shared a name](../tests/migration/shadowed_range.vive491) | A bare `..` in a call or `invoke` now sees the selected input place. This includes a [call passed to an imported fragment](../tests/migration/deferred_range.vive491). Write `` pass(`item`)? `` there to keep the literal caller place. For a fixed column, migration renames it to `item_row` and updates its explicit uses. The range or a rewritten `..row..` fallback still selects the outer `item`. |
| [A selected path indexed an array using a caller’s place](../tests/migration/selected_index.vive491) | Migration passes the index explicitly. For example, `[rows[choose]]` needs a `choose` input even when the caller supplies `rows`. [A field label](../tests/migration/member_slot.vive491) such as `box.choose` needs no `choose` input. |
| [A selected signature supplied a worker input or opened field](../tests/migration/worker_labels.vive491) | Migration passes `Single` alongside `alpha` to `Direct`. The selected `{key}` reads the worker’s 7. It also passes `Group` to `Fields`, where `pass(..)` reads the opened `item` from `Entry(5)`. The caller keeps its own `alpha` (91) and `item` (21). |
| [A row or caller supplied a worker label](../tests/migration/worker_labels.vive491) | The numeric row keeps the input name `alpha` from the call. The next row names that input `beta`. Migration adds a column for the label. The body reads 3 and then the worker argument 7. Both calls to `pass(..)` still receive the caller’s `item`. In `Again`, the draft selected `low`, then `high`, through both spellings of `item`. Calls that enter a row supply both places and the worker label. In `Forward`, the selected cell gets a separate name so `pass(..)` still receives the worker’s 7. An opened field can also supply a row. `Open` reads the grouped field 1, while the last row reads the literal 40. Both calls to `Relay` produce the label `item`, even when the argument is 7. Passing the label through `Relay` and `Mixed` lets both blocks read the worker’s 2. Calls to `Again` or `Mixed` that skip the worker pass `_` for its unused label. |
| [Two calls forwarded different spellings of one name](../tests/migration/forwarded_selection.vive491) | The omitted input selects `{n}` and contributes 77. The second call supplies bare `n`. The draft chose `ID_n` before reading 1 for the value. Migration saves that spelling and forwards the input without adding another pair of braces. Together the calls return 7751. |
| [A static assignment remained visible after an expansion](../tests/migration/escaped_assignment.vive491) | The inner fragment sets `n` to 3. Both callers read 3 after it finishes. The omitted `key` supplied the spelling `n` in `Wn` before the assignments. A later expansion sets `n` to 7 for `W{n}`. Migration exposes the selected name and saves the original spelling before the outer call. In the final expansion, the loop adds 1 and 3. Migration adds `syntax {n}={n}` for the hole forwarded outside that loop. It reads the caller’s 1, so the total is 764. |
| [A caller passed both `{n}` and `n` to a fragment](../tests/migration/deferred_column.vive491) | The draft resolved `{n}` inside the helper, where `n` selected 5. It assembled `Pn` from the bare spelling before the caller selected 6, 7 or the ordinal 0. Migration passes the column name explicitly and saves the earlier spelling before the caller’s first static binding. Each of the three calls adds 285. |
| [A caller bound a separate braced column](../tests/migration/inner_column.vive491) | Inside `static for {n} in [7, 11]`, the caller passes bare `n` as `key`. The draft read the inner `static for key in [4, 5]` through `{key}`. Migration writes `key` for that operand to preserve each inner value. |
| [A fragment input named a static column](../tests/migration/supplied_binders.vive491) | The draft substituted the caller’s name for the entire `{item}` in `static for {item} in [word]`. Migration writes `static for item in [word]` so `slot:item` still declares a word. Bare `item` also selects a place in the next loop and the constant 5 after `static item := 5`. If an enclosing loop supplied the keywords, migration recovers the binder and its scope. It saves names assembled before that loop, such as `f_n` here. If a helper reads both `n` and `{n}`, it passes the shadowed outer column through a separate input. |
| [A template substituted a worker body](../tests/migration/generated_workers.vive491) | Migration keeps the worker’s input name and writes `{item}` or `{local}` for the number supplied by the template. A family can have a parameter named `local`. Only a fragment can follow its parameters with a private `local` list. The fragment adds the caller’s `bias` to 1 and writes 2. The family and the loop contribute 3 and 4. In `Pair`, the declaration and call both use `f_{C}`. Keeping the assembled name lets each call find its local worker. Both workers return 40 in the first call. In `Selected`, the static binding, condition, cell and argument to `Finish` all read `{i}`. The result stays 60. In `Change`, the inline list `[alt]` stays inside the worker where `alt` is declared. Only `right` receives the edit. In `Mix`, `value(..)` reads the opened field `i`. Passing `{j}` to `Mix` retains 12 from its caller. `Open` returns 19. |
| [A local function and its caller used the same name](../tests/migration/generated_workers.vive491) | `Route(total,i)` passes the local input 7 even though the caller’s `i` is 99. `Route(total,11)` passes 11. Migration keeps `i` for the local slot and `i_arg` for the template input. `Check()` still reads the slot through `value(..)` on both calls. In `Pair total j` the first signature omits `j` and uses the caller’s 62. The second supplies 1, giving 63. |
| [A helper read a column in one call and an explicit input in another](../tests/migration/generated_workers.vive491) | Inside `Column`, `Two` forwards the local `i` to `value` and reads `j` through the selected column, giving 705. In `ordinary(2)` it forwards 2 and reads 11, giving 211. When the same source needs different bindings, migration adds a numeric input and uses `static if`. Check which mode to supply at any additional call. |
| [A static row supplied an input name or value](../tests/migration/selected_workers.vive491) | When the draft substituted the first role, migration writes `fn({item} alt:word)`. When it kept the role and substituted the body, migration writes `fn(item:word):word => {item}`. The two fragments assign 17 and 6, so `main` returns 23. If a syntax input also names a numeric column and the worker label needs review, give the column and its uses a distinct name in the draft. |
| [A fragment supplied a worker input name](../tests/migration/grouped_workers.vive491) | The draft gave the first input of `add` and `pick` the name `true` or `read`, depending on the caller. Migration writes `{key}` in both headers and quotes the supplied names. It indents the nested blocks and keeps the expression after the multiline header. Both callers contribute 19, so `main` returns 38. |
| [A fragment selected a caller’s input group](../tests/migration/group_captures.vive491) | The draft read `Small.max` from a group and forwarded it to `pick(..)`. Migration passes `syntax Small` through both fragments, preserving 91 even though the file declares `type Small = u8`. A worker supplies `` syntax `true` `` and `` syntax `match` `` to `Use`. The two group selections use the same quoted spellings. |
| [A worker received opened fields by name](../tests/migration/opened_fields.vive491) | In `Inside`, the patch keeps `left` and `right` local to the fragment that opens the pair. In `Open`, the caller supplies the worker call. The patch passes both names as syntax so the supplied block can borrow `left` and edit `right` with `invoke carry .. ?`. |
| [A caller named a jump target in a nested fragment](../tests/migration/captures.vive491) | In `Twice`, the first call to `Count` gets a private label `up`. The second gets `down` through a syntax input because `main` jumps there. |
| [A fragment accessed a caller place by name](../tests/migration/captures.vive491) | The patch passes each observed place through the nested expansions that need it. In `Save`, the worker returns `saved` to the caller through `..`. Its unused `previous` output stays local to the fragment. An [opened field](../tests/migration/field_capture.vive491) keeps the name the fragment read. A [private local](../tests/migration/private_forwarded.vive491) named `value` becomes `value_local`. The nested expansion writes 7 to the caller’s `value` while the local still holds 5. A `place` input keeps reads and edits on the original storage. In the [nested example](../tests/migration/rebound_places.vive491), the patch names the separate argument `n_arg`. `next(..)` edits the caller’s `n` while `n_arg` equals 5 at the first call and 7 at the second. |
| [Different callbacks used different caller places](../tests/migration/disjoint_callbacks.vive491) | `Select` reads `place id` and passes the names `syntax a=a` and `syntax b=b` to `expand visit(value, ..)`. Only the selected callback binds its place. Calling `Select(id, Left)` works without a place named `b`. The two calls return 7 and 9. |
| [A callback ran twice with different overrides](../tests/migration/callback_defaults.vive491) | The [selector](../tests/migration/callback_steps.vive491) takes the caller’s choice of `VisitLeft` or `VisitRight`. In the first call, a private fragment passes the place before the override `tens=3` so `units=tens` still uses 3. The second call uses `..` and keeps both defaults. The caller returns 71068. |
| [One expansion selected different fragments](../tests/migration/fragment_choice.vive491) | In `expand step dst x ..`, each step receives the operand type, so adding 1 to 255 wraps for `u8` and returns 256 for `u16`. Only `AddOne` edits `seen` and has a saved `delta`. Its direct caller still supplies 3. If a selected fragment ignores the extra type, the patch can pass `word` for that unused input. |
| An imported fragment used the caller’s type | If the draft chose a different type at a scalar conversion, member, local or worker annotation, or type argument, the patch passes the name as a `syntax` input through nested expansions. With the caller’s `type Step = u16`, `Step(255) +% 1` still gives 256 even if the fragment’s file declares `Step` as a byte. |
| [A fragment called a function from the caller’s scope](../tests/migration/workers.vive491) | Each expansion receives a `syntax` input for the built-in, file procedure or local function it calls. In `Adjust`, `x` belongs to the local function. Its capture `offset` needs a `place` input. The parameter `y` also names a caller place, so migration passes the name as `syntax`. |
| [A standard library fragment used extra caller places](../tests/migration/sdk_fragments.vive491) | Migration compares the selected draft and current signatures. In `Explicit`, the default `helper={prefix}CompactMagnitude` selects `AlignCompactMagnitude`. For `AlignCompactMagnitude`, passing `..` supplies the caller’s `value`, `mag`, `offset` and `fraction`. A diagnostic `UlebGroup` keeps the fault destination and both policy flags. The tool stops if the old library called your worker in place of a built-in, including a closure in a package or a selection such as `calls Short: min`. For that selection in `AlignCompactMagnitude`, move the calculation into a local fragment. Pass `Short_min` as a syntax input and forward `value` and `mag` from each caller. Check reordered inputs against the signature shown in the diagnostic. |
| [The library added inputs before your arguments](../tests/migration/sdk_fragments.vive491) | In `clip`, `expand SaturateIntegerBits .. f32 word false false 0` forwards the caller’s places and still clips 256 to 255. For indexed sorting, check the first place passed to each worker. Here it was `vec`, even though both callers have a local named `child`. The patch supplies `vec` explicitly to `IndexedPivot` and `IndexedDirection`. In `prefix_pair`, the draft comparison first bound `order` inside `IndexedEqualPrefix`. The patch declares that output in the caller. The enclosing `EqualPrefix` forwards `order` as a place and the `ordered` label as syntax. [Indexed selection](../tests/migration/indexed_select.vive491) also names the store the workers received. Here `expand IndexedSelect vec ..` selects the vector even though a local is named `store`. If one expansion used different first places, write a local fragment with separate inputs. |
| [A fragment supplied names to a static loop](../tests/migration/static_binders.vive491) | In the `RowSums` call, the row name `src` is private. The patch lists it after `local`. The index `pos` also names a caller value used after the loop, so the patch passes it as a `syntax` input. |
| A fragment argument was evaluated repeatedly | Check the number of evaluations and their side effects. An uninstantiated template may need a caller to reveal the old selection. |
| [A caller supplied a block](../tests/migration/fragment_blocks.vive491) | Migrate the known callers together. The patch inserts `..body` in the branch or loop where the draft placed the caller's statements. It forwards the block through nested expansions and supplies `let _:word` for an empty visit when the new fragment requires a block. This declares an unused local. If callers placed the block at different depths, choose its scope and align the callers before retrying. A provider migrated alone has no evidence of external uses. Review assembly continuations by hand because selection can omit a splice. |
| [A worker captured a name from the caller’s block or expression](../tests/migration/worker_capture.vive491) | Draft 491 could bind the caller’s `i` to the worker’s input. To preserve that binding, the patch adds `syntax i`, writes `fn({i}:word)` and forwards `i` through each expansion. It can also pass a computed name’s prefix, a group name, an opened field or a signature selector. A call such as `expand Offset y (i + 3) Full` supplies the default signature explicitly so its input `i` stays visible to the expression. Test with different values for the caller and worker. |
| [A fragment shared a label or introduced a place](../tests/migration/fragment_bindings.vive491) | The patch passes a shared name as a `syntax` input and writes `{target}:` for a supplied label. If the caller uses a generated place such as `cell_a`, it supplies the prefix of `cell_{i}` as a syntax input. The default `left=(scratch_a)` becomes `left=({scratch_}a)` so the default and body use the same prefix. For a whole name selected by a static loop or a record field range, the patch passes the shared name or table and lists private fields after `local`. It lists private destinations of physical operations after `local`. In an indexed edit, it keeps the resident in the block and passes any name the caller reads after expansion as a `syntax` input. |
| An import, selector or alias chose a declaration implicitly | Check the selected provider and the public names visible to downstream callers. Two aliases of one draft value module still name the same declarations. Unpublished types stay private. |

### Check names and permissions by hand

- Empty membership tests read their integer subject, including
  `x in []`, `x in b""` and `x in 2..1`. The draft sometimes accepted
  an uninitialized place or a float here. Initialize the place, or
  use `x.bits` if you intend to test the float’s encoding. Write
  `false` if you intend to skip the read and its effects.
- Use `low <= x && x <= high` to compare floating values. Older
  compilers sometimes accepted `x in -1..=x` for a float. If any
  operand has effects, bind the subject, lower bound and upper bound
  in that order before comparing them.
- [Quoted import paths](../core/spec/SPEC.md#importing-files-modules-and-procedures)
  use Vive text escapes. Write `\\` for a literal backslash.
- In an expression, attach type arguments to the name, as in
  `first<u8>(rows)?`. Keep each identifier in a parameter, bound or type
  in one token. The converter joins [split literal names](../tests/migration/type_words.vive491)
  where the draft read a declaration, annotation or application. Keep the colons together in `Color::Red`.
  A grouped call inside a fragment uses that fragment’s places. Pass
  any caller places it needs as arguments. Check qualified indices when
  forwarding a path across modules. If you pass `rows[Slot::Pick]`,
  `..` selects your `Slot::Pick`. To use the fragment’s own code,
  pass `rows` and write the index in the fragment or its default.
  If a default `item=rows[i]` used a caller place `i`, add `syntax i`
  before `syntax item` and supply that place to `expand`.
- Check inferred widths when a nested call forwards input groups or replaces
  a forwarded value. Given `fn keep<T>(value:T):T => value`,
  `[keep(.., value: 2)?, -1]` has type `i64[2]`. Write
  `keep<word>(.., value: 2)?` to keep the word row and its checked
  refusal at `-1`.
- Write `invoke bump(n => saved, step)?` for the draft
  `invoke bump(n, =>, saved, step)?`. The converter joins the three
  operands in a selected call or literal `invoke`. Without parentheses,
  keep the input, arrow and destination together as `n=>saved`. Review calls
  whose tokens come from a template. The worker receives a private
  word. Only success writes `saved`.
- Review [restricted calls](../core/spec/SPEC.md#vc-008) with storage
  groups or scalar writebacks. Draft 491 counted `%Pair` as one position
  and `x, =>, saved` as three when matching a named permission.
  In `permit[sync@target] invoke flush(%Pair, target)?`, a two-field
  `%Pair` puts `target` at input 2. If migration refuses a worker that
  accesses a different resource, correct the worker and use `sync@2`
  for that input in the draft. For overlapping field paths, the longest
  match now wins in either argument order. With `box.pair, box.pair.right`,
  `sync@box.pair.right` selects input 1 and `sync@0.right` selects
  the field of input 0. Review the resource before changing a grant.
- Export a [byte map](../core/spec/SPEC.md#packed-byte-maps) with `pub map`.
  Select the mapper by its local or qualified name. If it needs spawn
  authority, end the public declaration with `!{spawn}`.
- Review each [package promise](../core/design/packages.md#pin-a-public-promise)
  against the original library before replacing a pin. Its `when`
  conditions now form an array and can name nested defaults. Check
  which methods each caller selects. A pinned frame now records each
  source label and its mode in `frame.logical.formals`. An unchanged
  fragment can gain `control` and `exits` entries. Check the block
  order and transfer targets in the fragment and its helpers before
  replacing the `template` pin. If a promise fails, apply the proposed
  patch to a copy and inspect that member with
  `./vive package contract PROJECT --entry MEMBER`. Migration leaves
  promise files unchanged.
- Recheck [proof coverage](../core/design/checked-declarations.md#check-proof-coverage)
  for the migrated entry with its actual imports. The same declaration
  reader handles standalone functions and library workers. Inspect the
  selected workers, their input roles and both exits.

## Recheck draft proofs

A successful migration checks the new program. It does not establish
that the old and new programs return the same results. Compare the
reports for the entry, inputs and providers your application uses.
Read each field's `status`, `claims` and any `assumptions`. For a declined
check, read `firstUnsupported`.

| What you checked in draft 491 | Where to start in the new report |
| --- | --- |
| `sourceTyping`, `sourceLexical` | `sourceContract` checks the signature. `sourceFramed` recovers operations from the body. `sourceProgram` compares completed executions of the recovered and linked graphs. |
| `valuePreflight`, `valueResults`, `renderedValue` | Inspect `typing`, `referenceFrame`, `renderedWorker` and `renderedExport` with the regenerated C header. Check which input values its parameter types can represent. |
| `ownerWorkers`, `markedWorkers`, `ownerLifecycle` | Inspect `sourceOwnership` for both physical exits and `referenceFrame` for live storage, loans and releases. Review logical transfers separately. |
| `sourceTaskResults`, `sourceTaskWindows` | Inspect `sourceTaskObservations` for ticket consumption on ordinary returns and `sourceSchedule` for matching worker steps. |

These checks have different premises and conclusions from the draft
checks. Try two examples.

```sh
./vive coverage surface/tests/concurrency/scopes/partition.vive run
./vive coverage surface/tests/results/returned.vive constant_success
```

For [`partition`](../surface/tests/concurrency/scopes/partition.vive),
each issued ticket reaches one consumption on an ordinary return.
This alone leaves open whether the captured windows cover the original
bytes and which result the caller returns if every launch is denied.

For [`constant_success`](../surface/tests/results/returned.vive),
`scheduledOwnership` proves ownership through successful Reference
scheduler steps. The projected `scheduler` also proves typing, world
validity and the declared exit. Its frame carries the tag and scalar
payload of `Answer`. See the [scheduler profile](../core/design/checked-declarations.md#check-proof-coverage).

## Replace draft SDK value wrappers

The draft could load a second standard library for braced source. Its
wrappers defined their own domains, tags and behavior on refusal.
Migration replaces bundled `std.order` calls with `min`, `max`,
comparisons and inclusive membership tests. If the caller only needs
[byte equality or UTF-8 validity](../tests/migration/sdk_predicates.vive491),
the patch uses `==` or tests the success of `utf8_validate`.
A local file that shadowed the SDK keeps its own import. For example,
a project’s `std/vector.vive` can declare its own `Vector` resource.
The converted file qualifies the SDK operations and keeps the local
name for its resource.

When standalone files need a bundled module’s domains or stored
outcomes, the patch includes a local file such as `le_values.vive`
beside the first input. It keeps the declarations used by the callers,
their checked workers and their finalizers. Migrate clients that
share these types together so every alias names the same local
declarations. The tool chooses a fresh name if the file already
exists. Include the new source when you commit the patch.

For example, the [draft byte-field caller](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/le/client.vive)
uses both byte orders. The converted `read_be` still converts between
their nominal width types. A one-byte write of 256 returns `Err(1)`
and leaves the bytes alone. The [draft vector caller](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/examples/stdlib/vector.vive)
keeps its vector in the successful `Ok(vec)` arm until release.

A local `min` or `max` keeps its own meaning. If you select a different
UTF-8 validator with `--core-library`, the local wrapper calls that
validator, including on inputs the SDK would accept.

For a manifest, the patch registers the new files as modules and
selects their SDK workers. The [draft standard library examples](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/examples/stdlib/vive.toml)
keep all six exported procedures. When packages share a value type,
the first caller in dependency order owns the new module. Other
callers import it from that package. The patch adds a direct dependency
if needed, so a value returned by one package still has the type the
other expects. Review the changed manifests and include the new files.

If a public declaration stores an iterator in its result, the tool
asks you to review the change to its exits. Use the following examples
when adapting a call by hand or replacing a local wrapper.

- The migrator maps the [draft text aliases](../tests/migration/text_aliases.vive491)
  `utf8_str_trim_left`, `utf8_str_trim_right` and `utf8_str_lines_any` to
  `utf8_str_trim_start`, `utf8_str_trim_end` and `utf8_str_lines` respectively.
- For [draft searches](../tests/migration/text_search.vive491), the tool
  replaces `utf8_str_find_edge_byte` with `utf8_str_find_byte`. It replaces
  `utf8_str_match_indices` and `utf8_str_rmatch_indices` with
  `utf8_str_matches` and `utf8_str_rmatches`. Keep using
  `utf8_match_indices_next` for the byte offset and view. Regenerate
  host bindings that embed `Utf8Split`, which no longer stores an ASCII mask.
- [ASCII word cursors](../core/std/coverage/TEXT.md#search-split-and-trim)
  keep only the unread byte range. Remove imports of `AsciiLaneCache` and
  regenerate host bindings that embed `Utf8AsciiWords`. To save a cursor
  position, call `utf8_ascii_words_clone(text, iter)?`.
- Replace [draft `byte_copy_into`](../tests/migration/byte_copy.vive491)
  with `byte_copy(src, dst)?` to discard the count. A physical call
  supplies `_` for the count. Copies, moves and fills retain the
  mutable byte view descriptor, so omit `edit`.
- For a [writable byte plane](../core/std/byte_plane.vive), pass the
  backing descriptor directly. The row call
  `byte_plane_row_mut(edit data plane, y)?` becomes
  `byte_plane_row_mut(data, edit plane, y)?`. The row still writes into
  `data`. Its length excludes readable padding.
- [Splitting, sorting and marking borrowed views](../tests/migration/borrowed_views.vive491)
  also take plain view arguments. Keep `edit` when you bind a writable
  window such as `data:mutbytes := edit buf[..]`.
- [Byte index policies](../tests/migration/byte_policy.vive491) borrow the
  query in `digest`, `matches` and `append`. Migration removes explicit
  `edit` markers from borrowed parameters of local implementations and
  their direct calls. When [signature defaults](../tests/migration/byte_roles.vive491)
  would restore `edit`, the patch writes `view`. Commas keep each group’s
  type and permission. The builder keeps `edit` on its backing store.
  If [your procedure](../tests/migration/byte_group.vive491) uses the
  `ByteSearch` group from `HashBuckets`, migration writes
  `edit policy:&P edit query:bytes` explicitly to preserve its draft roles.
  The family's default type for `cells` stays inside the family in 1.0.
  The patch gives the caller's `Storage<K,V>` group an explicit
  `cells:slots<ByteSlot<K,V>>` input.
- [Bit writers](../tests/migration/bit_writes.vive491) retain the output
  descriptor. Migration turns `bits_write(edit dst pos, width value)?`
  into `bits_write(dst, edit pos, width value)?`.
- [SHA compression and stream updates](../tests/migration/sha_stream.vive491)
  borrow writable byte views. Migration removes `edit` from those calls
  even when you choose the stream's name. It keeps the declared roles
  of your own compression worker.
- [Row conversion and transpose families](../tests/migration/row_family.vive491)
  borrow the destination view, including in private layouts. Migration
  removes `edit` at calls to those generated workers and forwards the new
  family inputs. For `Int32Rows`, the provider list names the workers
  selected by the draft. Here `[custom]` becomes
  `[int32_custom_integer_layout]`. Your own layout keeps its declared roles.
- When an SDK family expands [a fragment you supply](../tests/migration/panel_transfer.vive491),
  migration gives it explicit inputs from the generated procedure.
  In `TransposedPanels TryPair`, the transfer reads the layout, binds
  `regular` locally and forwards the panel inputs with `expand CopyPanel ..`.
- Pass a plain writable view to [file reads and page operations](../core/std/native-services.md).
  For a native `F32RowWorker` or `F32InputWorker`, keep `edit` on the
  worker and omit it from the output view.
- Match the checked outcomes of [UTF-8 validation](../core/tests/integration/packages/value_imports/lib.vive)
  and [sorted search](../examples/stdlib/search.vive). For example, failed
  validation returns the valid prefix and the error length. Decide which
  result the old caller should see.
- Select `owned_vector`, `owned_deque`, `map`, `set` or `byte_ranges`
  in the [manifest](../examples/stdlib/vive.toml). The
  [vector](../examples/stdlib/vector.vive) and [map](../examples/stdlib/hashmap.vive)
  callers show who owns the collection after each operation.
- Pass shared deque and list views directly to queries. Use
  `deque_iter_len(view, cursor)?` to read a cursor and
  `deque_iter_next(view, edit cursor)?` to advance it.
  For membership, use `list_contains(&list, &key)?`.
- Migration uses the selected SDK signature even when the draft wrote
  [type arguments](../tests/migration/sequence_reads.vive491) after a space.
  For a [shared read](../tests/migration/search_reads.vive491), pass a loan
  directly, as in `packed_get(view, 0)?`. Borrow an owned key with
  `&key` in `slice_binary_search(rows[..], &key)?`. In a search driven by
  the caller, pass the original view and move the pending decision.
  In a [slice sort](../tests/migration/slice_order.vive491), use
  `slice_sort_by(edit child, policy)?`. Migration keeps the child edit
  and passes the shared policy directly, including inside a split callback.
  In a [namespaced callback](../tests/migration/namespace_slice.vive491),
  the patch selects the imported worker by its declared name. For example,
  `reverse_mut(edit child)?` becomes `slice_reverse_mut(edit child)?`.
  For [structural keys](../tests/migration/structural_reads.vive491),
  keep the edit on the accumulator or result. For example,
  `equal_ref_owner(edit a b same)?` becomes `equal_ref_owner(a b, edit same)?`.
- Replace the old word helpers with a loop over the span. For endian
  reads and writes, preserve the byte width, offset and short-input behavior.

## Distinguish refusal from a trap

When you migrate a package, braced value functions keep the checked
arithmetic of draft `package run` and calls from other workers.
For example, a word increment at the maximum word refuses, and
`if try invoke` can handle the refusal. Draft `package run --surface`
on a named value used the standalone trap behavior. If you relied on
that option, review the function’s arithmetic policy and its callers.

Draft 491 could report different outcomes for the same failing input.
In [this scalar example](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/match-return-arms/candidate.vive),
Reference reported a trap both for the bare return in `run(0, 1)` and
for division by zero in `run(0, 2)`. The fixed-input native executable
reported ordinary refusal for both.

By default both inputs refuse. Migration writes `fail` for the bare
return and keeps implicit integer arithmetic checked. The same worker
uses the same policy whether you migrate it alone or with its callers.

If a standalone numeric failure must fault, preview
`./vive migrate FILE --arithmetic trap`. Repeat the option with
`--write` to apply it. This adds `[trap]` to braced value bodies in the
file and its dependencies, including generated value adapters. Bodies
with live owners stay checked. Packages and explicit arithmetic policies
keep their original behavior. In the scalar example `run(0, 2)` now
faults, while `run(0, 1)` still refuses.

An invalid index or window refuses under either arithmetic policy.
For example, with an empty byte input,
[`input[0]`](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/build/library/bytes.vive)
trapped in standalone draft Reference. The migrated function refuses
even with `[trap]`.

**A nested fault bypasses the caller’s failure handler.** In the
[slot example](../tests/migration/checked_slots.vive491), draft Reference
reported a trap for `next(4)`, while `try invoke next(4, high)` refused
and `main` continued. With `--arithmetic checked` (the default), both
calls refuse. With `--arithmetic trap`, both fault. This can change
owner cleanup even if the caller uses checked arithmetic. A parallel
worker that can fault is rejected. If that worker is among the selected
callers, `--write` leaves all files unchanged. Test failing inputs
through each public entry and its callers. The Boolean C export of
`next` returns false for either failure. The export of `main` succeeds
with 3 only in checked mode. Slot conversions still check domain bounds
and preserve signed word bits.

A delegated provider can carry a negative integer in a word slot.
The [provider example](../tests/migration/permit.vive491) sends −1 as
`i64(n).bits` and reads it back through `i64.from_bits`. The draft checker
records a fixed exit for `identity<word>`, so the wrapper constructs
`Ok` after validating the result. For a Boolean
payload, only 0 and 1 are valid. On `bit(2)`, draft Reference traps
and draft native refuses. Both migrated targets refuse.

An edited owner stays with the caller. In the
[draft vector helper](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/vector-views/control/std/vector.vive),
`len_zero` converts the length to a domain that allows only zero.
On a nonempty vector, draft Reference traps. The migrated helper
refuses the conversion and returns the vector for the caller to release.

In a standalone file, migration can add a private function to convert
an imported worker's public domain. For example, it can import
`arithmetic` and return `word(calculate(arithmetic.Word(x))?)` for
a full-width unsigned domain. A private argument domain needs review.
Choose a public entry that accepts the caller’s word.

In a package, a slot caller in another file can use a checked public
word entry in the provider. For example, if `add(x:Digit)` took a raw
word in the draft, `add_words` checks that word against `Digit` in
the defining file. An invalid value takes the caller's refusal edge.
Only the provider needs to name the domain. If a C export also needs
this conversion, it shares the entry.

## Keep a draft C interface

A draft value function could pass a record or variant through several
64-bit words. When the package manifest names a C export, migration
keeps the typed function for Vive callers and routes the C symbol to
a generated word entry. For example,
`stdlib_search.run` still returns a `Report` to Vive. A C call of
`vive_search` still takes pointers for the tag and two payload words.
An insertion index uses tag 2 and leaves the last word zero.
If a dependency owns the function, migration imports the word entry
from that package. If `[[exports]].procedures` selected the function,
an alias in the same group keeps its C symbol and placement.

A standalone file has no such export declaration. Running
`./vive export` on the migrated function can change its C signature.
For example, a typed `Result` can return through one snapshot pointer.
To keep separate tag and payload pointers, migrate the package or
return the two words from a wrapper and export it under the old symbol.
The [scoped worker example](../surface/tests/concurrency/scopes/source.vive)
shows the two-word result.

If an earlier `build-lib` header included the checkout path in a C
type name, use the name from the rebuilt header. For example, the
[packet caller](../surface/tests/build/library-group/packet.c) uses
`vv_obj_Packet` for the entry file’s `repr C` record. A local record
or variant named `Ticket` carried as a snapshot uses
`vv_snapshot_Ticket`. Single and grouped exports use the same names.

Rebuild both libraries if they exchange a type from a dotted standard
import. For example, `std.result` gives `Result<word,word>` the same C
type name across installations. The [two-library caller](../surface/tests/build/library-group/result.c)
passes the snapshot directly between the generated interfaces.

In a `build-lib` [result struct](../core/spec/SPEC.md#returning-a-c-struct),
a record or variant can occupy one snapshot field. Read success fields
when `ok` is set. Read refusal fields when the header declares `refused`
and it is set. Otherwise there is no payload.

If you rely on [`renderedViews`](../core/design/checked-declarations.md#check-proof-coverage),
check the exported function because the proof also covers its byte operations.
One way to retain the proof is to put the loop and domain checks in
`paint_c(edit lane:mutbytes, value mode:word) -> tag payload:word`,
then call it from the typed function to build the `Result`.

A record uses field order. A stored variant uses the tag's position in
the declaration, starting at zero, followed by its active payload and
zero padding. The word entry checks incoming tags, payload domains and
padding even when the function ignores an argument. A Boolean input
accepts only 0 and 1. Narrow integers keep their 64-bit C ports.
Signed integers and domains keep their two's-complement bits. A mapped
variant follows its declared slot order on success. Refusal leaves the
caller's output words unchanged.
If the manifest has no `native` table and the export group does not set
`local`, migration adds the wrappers’ C symbols to `native.local`.
This lets the C compiler optimize the conversions with the function.
Rebuild the header and exercise the same C caller after migration.

## Check native input modes

A retained input can no longer silently modify owned storage. If
`fn add(q:Deque<word>)` pushes onto the caller's deque, change the
parameter to `edit q:Deque<word>` and each statement call to `` `add`(edit q)? ``.
The quotes select the procedure named `add`.
Apply the same rule to helpers that forward the deque or lend a
destination arena from a retained owner. A generic helper borrowing `&T`
can expose an arena when you supply `T`. When only a
private copy of a copyable record should change, use `val`.

In [fixed-width rows](../tests/migration/fixed_rows.vive491), the patch
removes `edit` when a call borrows a width or reads a table. For example,
write `fixed_array(shape, move data)?` and `row_vector_row(table, i)?`.
Keep `row_vector_push(edit table, move row)?` for insertion.

A byte destination can stay shared while the operation writes to its
backing storage. Check the destination and scalar modes when migrating
Base64, JSON, binary framing, row copies and OS transfers. Keep `edit`
on the stream or cursor that advances. Pass stored row positions and
packed word windows directly to read-only queries.

A draft header such as `edit dst offset value` declared all three inputs
editable. If the worker left the two scalars unchanged, its C wrapper
could still take them by value. Migration keeps the declared modes, and
1.0 passes editable scalars by pointer. If only the destination should
be edited, write `edit dst, offset value`, check the source callers and
rebuild the host against the new header.

A scalar edit can survive refusal. Build
[`read_cursor`](../core/tests/integration/source_forms/logical_calls.vive)
with `build-lib` and `--entry read_cursor`. With `uint8_t src[] = {77}` and
`uint64_t at = 0`, `vive_entry(src, 1, &at)` reads one byte, then refuses
the two-byte read. The cursor is now 1. The result has `refused` set,
`out_first` equal to 77 and `out_second` still 92.

The [heap example](../tests/migration/lengths.vive491) shrinks capacity from
9 to 3 with one item present. The converter changes the call to
`heap_shrink_to(edit heap, minimum)?`. Only the heap needs `edit`.

Check field names and return types in the regenerated bindings.

- In C and C++, a public `repr C` record has one member per field. If
  `width` is the first field, replace `item.f0` with `item.field_width`
  or `item.width` under [`members = "source"`](../python/README.md#generate-c-for-an-existing-build).
  Keep the ordinal names in private carriers and variant payloads.
- For a [host method that edits a mobile record](../core/design/packages.md#edit-a-mobile-record-from-a-host-method),
  update the C or C++ loan type and helper names. For `Image`, replace
  `vv_loan_Image` with `vv_value_Image_loan`. Use the new name with
  the same `_bind`, `_open` and `_close` suffixes.
- In [borrowing Rust bindings](../core/tools/native.md#c-and-rust-exports),
  replace `(ok, value)` with a match on `Ok(value)` and `Err(value)`.
  Several values form a tuple inside each branch. An empty refusal payload
  still gives `Option`. For Rust keywords, use raw identifiers such as
  `r#type` in the caller and plain names such as `type` in `--members`
  maps. The [naming rules](../core/spec/SPEC.md#vc-013) list the exceptions.

## Check nested type selectors before accepting a rewrite

A public signature can stay identical while a generated type changes.
The [selector check](../tests/migration/check_selectors.py) copies the
[retained draft sources](../tests/migration/selectors/) and follows a type
through two fragments and nested loops. One case selects the caller's
`u16`, one the enclosing `u32`, and two the inner `u8`. A file-level `u64`
distinguishes accidental fallback. Keep the originals and migrate copies.
Set `baseline` to the draft launcher and `candidate` to the compiler
that will consume the migrated files. Run migration from a source checkout.

```sh
work=$(mktemp -d)
python3 tests/migration/check_selectors.py prepare "$work/original"
cp -R "$work/original" "$work/migrated"
for file in "$work/migrated"/*.vive; do
  ./vive migrate "$file" --write || exit 1
done
python3 tests/migration/check_selectors.py compare "$work/original" "$work/migrated" \
  --baseline "$baseline" --candidate "$candidate"
```

Both Reference and native code must return 65535, 4294967295, 255 and
255 for `col748`, `link748`, `arg748` and `low748` respectively. Agreement
between engines alone is insufficient. Preserve a rejected migration
and its diagnostics rather than editing it into a passing run.

## What the check establishes

The draft reader uses the original source and selected dependencies to resolve calls, slots, numeric operations and generated rows. For source files, one 1.0 compiler session checks each selected entry file and reads every module’s signatures from the proposed source in memory. For a project, migration resolves relative paths, absolute paths and symbolic links at the original locations. It checks Git revision pins and reads public promises there. One package compiler session checks temporary copies of the proposed sources and reads each package’s signatures with its selected features. The temporary package cache and sources are removed together.

The command compares the public inputs and both result rows, including declarations in a separate module interface. For a physical procedure, it compares the ordered slots on entry and on both exits. A sibling type may now carry its owner’s name, as in `reader.ByteKey`. Changing an unnamed result to a named output counts as a role change even if the types match. Migration does not run your test suite or establish behavioral equivalence on every input.

Run `python3 tests/migration/run.py` in the checkout to replay small independent examples through the two compilers, Reference and native code. It also [migrates the earlier scoped workers](../tests/migration/scopes.py) and compares their typed Reference results and byte edits with the original expected values. For a real application, use its tests to check observable writes, returned owners, borrowed views and host effects. A successful type check alone cannot show that two programs calculate the same value.
