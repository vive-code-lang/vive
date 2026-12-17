# Compiling Core packages

A `vive.toml` manifest tells Vive which sources to check together and which procedures to expose to programs, tests or a C host. A library can contain both Surface and Core. Start with the [small program](#build-and-run-an-application), try a [mixed module](#mix-surface-and-core-procedures), or [build a library and header](#build-two-clients-of-one-library) from the checked-in fixtures.

Run the commands below from the repository root with Python 3.11+, the [pinned Core toolchain](../README.md#try-it) and Clang for native builds. Build the package compiler once with `./dev build packageCore`. The [Python wheel](../../python/README.md) also provides the package driver without a Lean installation.

While editing the compiler, use `./dev package` to build `packageCore` before each invocation. Package paths are relative to your working directory. Lake writes to standard error, so you can pipe a query such as `./dev package interface core/tests/integration/packages/wire` directly into a JSON reader.

## Build and run an application

Create a temporary project with a program and a test. The program parses a decimal string using the `ascii` library. Its test calls the same procedure and checks the result. The [integration test](../tests/integration/packages/native_applications.py) exercises both targets after a source edit.

```sh
project=$(mktemp -d)
cat > "$project/vive.toml" <<'TOML'
[package]
language = "1"
name = "calculator"
version = "1"
[dependencies]
std = { modules = ["ascii"] }
[bin]
answer = "answer"
[test]
decimal = "decimal"
TOML

cat > "$project/lib.vive" <<'VIVE'
places: word
fn answer() -> status
  ascii_decimal "42" 255 status ?
fn decimal()
  status = answer()?
  guard status == 42
VIVE

./vive deps "$project"
./vive lock "$project"
./vive check "$project" --locked
./vive build "$project"
./vive test "$project"
```

`deps` shows the selected dependencies, `lock` writes them to `vive.lock`, and `check --locked` checks the sources against that selection. `build` writes `.vive-build/answer` next to the manifest. `test` prints `decimal: exit 0`. Try `./vive run "$project" --bin answer` to execute the program. It returns **42 as the process exit code**. Change `"42"` to `"43"` in `lib.vive` and rerun the test. The guard now fails and the test exits 1.

A program or test entry is a public procedure with no inputs and at most one result word. Returning without a result exits zero. A result from 0 through 255 sets the exit code. Refusal or an out-of-range result exits 1. The [entry wrapper](../runtime/program.c) implements this convention.

| Task | Command and behavior |
| --- | --- |
| Build native targets | `./vive build DIR` builds the declared programs and exported library. Select one with `--bin NAME`, `--kind static` or `--kind shared` before specifying `-o FILE`. |
| Run a program | `./vive run DIR --bin NAME -- ARG…` replaces the driver process, preserving its working directory, environment and streams. Omit `--bin` for a sole program. |
| Run tests | `./vive test DIR` builds each test in `.vive-build/tests/` and runs it in its own process. Any nonzero exit fails the command. Select one with `--test NAME`. |
| Trace callers and inputs across packages | `./vive package calls DIR` includes private helpers. Add `--entry MODULE.MEMBER` to see only the procedures reachable from one entry. |
| Check proposed spellings throughout a source package | [`./vive package inspect DIR --edits changes.json`](../../surface/EDITING.md#try-shorter-spellings-in-a-package) tries each edit, then checks the selected edits together. |
| Run a procedure in Core Reference | `./vive package run DIR --entry MODULE.MEMBER --inputs …` returns the observation as JSON. The [mixed example](#mix-surface-and-core-procedures) supplies actual inputs. |
| Troubleshoot a native build | Use `--debug` for development, `--debug-info` to keep the selected optimization level, or `--sanitize address,undefined` for instrumentation. See the [debugger guide](debugging.md). |

The shorter commands select the package driver for a directory or a manifest path. You can omit `DIR` when running the driver in the directory with `vive.toml`. `./vive package --help` lists the explicit package commands and flags.

## Choose a language and compiler release

Every source package, including each dependency, declares `language = "1"` under `[package]`. A standalone file uses language 1 when you pass it to a Vive 1.x compiler. A package's `version` identifies the package in dependencies, grants and diagnostics. For example, a library named `codec` with `version = "7"` still uses language 1 and its identity is `codec@7`.

To require a minimum compiler release, set `min_compiler` to a 1.x version with all three components, such as `"1.0.0"`. Run `vive --version` to see the installed version. The driver compares the numeric release, ignoring wheel build suffixes. It checks every source manifest before reusing any compiled package. The [1.x compatibility policy](../../docs/spec/CPU.md#compatibility-policy) tells you what to expect when upgrading.

For a [draft project](../../docs/migration.md), update each dependency’s sources and manifest, check the package and rebuild its `.vpkg` archive. Then update and check the dependent project.

## Declare dependencies and exports

`lib.vive` is the default source for a package without named modules. The [guarded reader manifest](../tests/integration/packages/guarded/vive.toml) selects `client.vive`, imports a local library and publishes a C symbol.

```toml
[package]
language = "1"
name = "guarded"
version = "1"
sources = ["client.vive"]

[dependencies]
wire = { path = "../wire", version = "1" }

[exports]
guarded_read = "vive_guarded_read"
```

The [caller](../tests/integration/packages/guarded/client.vive) selects
`wire_read` and `wire_copy` with `import wire (wire_read, wire_copy)`.
The [application](../tests/integration/packages/application/lib.vive)
uses `pub import` to expose both readers.

If a changed signature makes an existing call invalid, the diagnostic
can identify the defining member as `wire@1/wire_read`. When only a
reexport is available, the package diagnostic uses that public name.
For example, if you import only `std.words`, a result mismatch on
`words.find` names `std@1/words.Option<word>`. The standalone
runner uses the file’s local spelling, `words.Option<word>`.
When two spellings select the same type, standalone diagnostics and
signatures use the shortest visible name. Ties go to the first in
lexicographic order.
For a type with no public name, diagnostics and `vive signature ROOT`
can identify its declaration as `wire@1/lib.vive::Token`. The report
uses the same notation for a private frame and for types that appear
only on success or refusal. These labels carry no import rights.

- **Sources.** List entry files in `sources`. The loader follows file imports
  recursively, relative to each importing file. If an earlier entry already
  imports a file, you can omit its later listing. Keep it as an entry if
  you want to include it even after other files stop importing it.
  Entries in the same module can use each other's public types, frames and
  functions by name. This also applies to the top-level `sources` of a
  package with no named modules. Across modules, import the provider.
  To check an entry on its own, select the sibling's member explicitly.
  For example, `import "lib.vive" (TagA)` makes `TagA` available in both
  standalone and package checks. Selecting or re-exporting that same name
  still refers to one declaration. If a static loop selects a sibling's generated
  record fields, code members or table rows, import the name it selects. This
  orders expansion even when both files appear in `sources`. Sibling files
  at the same import depth publish their generated names together.
  In a whitespace-separated string, `sources = "reader codec/frame"` selects
  `reader.vive` and `codec/frame.vive`. Names with a suffix keep it.
  An array such as `sources = ["wire format.vive"]` lists literal paths.
  Feature sources and named modules use the same file list syntax.
  The flat source list starts with the base package and adds selected
  features in name order. A path shared by these lists keeps its first
  position. An entry file still belongs to a single module.
  Dependencies supply public declarations. Private functions have module-qualified identities. Nominal types, methods and host providers retain their defining package. The resolver diagnoses conflicting public declarations and dependency cycles.
  A [private record or helper](../../surface/SYNTAX.md#share-private-operations-with-a-sibling)
  can grant one sibling access to its layout or calls. Both files must
  belong to the same package. In a source label such as `parser@1/src/row.vive`, the
  package name and version each escape percent signs, `@` and path
  separators. Proof coverage uses these same labels for a sibling’s own
  declarations, including instances of families defined in that file.
  A compiled dependency retains the identities of the
  packages it contains. The importing package cannot reuse one of them.
- **Standard modules.** Keep `import std.ascii` in the source and select `std = { modules = ["ascii"] }` in the manifest. The driver admits each selected file once for the whole graph. Each caller sees its own selections.
- **SDK packages.** A dependency such as `adjust = { sdk = true }` resolves `packages/adjust/vive.toml` in the installed toolchain. To import that package under another name, write `offsets = { sdk = true, package = "adjust" }` and `import offsets (adjust)`. The package uses the ordinary source, feature and provider selection. The lock records `std` and standalone SDK packages by identity and toolchain revision, so the same wheel can move between virtual environments. A symbolic link at `std/` or `packages/adjust/` keeps that identity. Emitted C still includes the provider’s headers under `packages/adjust/`. Refresh an older lock containing the physical `std` path with `vive lock DIR`. The [installed toolchain example](../../python/smoke.py) creates a small package, moves the SDK, edits the provider and builds the client again.
- **Features and revisions.** A dependency can specify a Git `revision` and `features`. A `[features.NAME]` table adds sources and can override the default `[providers]` files. `--locked` checks identities, paths, features, provider choices and revisions. Editable sources come from the working tree.
- **Native authority.** The final host grants foreign, assembly and [ambient arithmetic](#use-the-callers-floating-point-rounding-mode) access in `[native].trust` with origins such as `wire@1/provider.vive`, `asm:wire@1/instructions.vive` and `std@1/ambient_f32.vive`. An archived worker carries the grants required by its reachable providers. Supply external provider objects with `--provider-object FILE`.

A bundled package can ship a C provider header beside its sources. Select it
in the host's `native.headers` by its path from the SDK root, for example
`"adjust@1/adjust.vive" = "packages/adjust/offset.h"`. The host still grants
that provider in `native.trust`. Package emission copies each selected SDK
package's headers beneath `runtime/packages/` and reports them as source inputs.
The same include works in the relocated C bundle with its runtime include path.
The [CPython package](../packages/cpython/README.md) uses this layout for
owned objects and private tuple/list construction across Python callbacks.

### Read function signatures from a library

If a host resolves functions by name, ask Vive to include their C signatures
in the library. Choose a public symbol unique to this package.

```toml
[native]
signatures = "packet_api"
```

In the [Python reader example](../../python/README.md), `packet_api` is a
constant byte array containing NUL-terminated JSON. If a worker needs
an external C function named `packet_api`, choose another table name.
The same rule applies to `[data]` and to `vv_owners_packet_api` when
the library exports owner or snapshot layouts.

When several workers call the same external C function, use the same
parameter roles in each declaration. Give the function a name distinct
from the package's public symbols. The check includes selected workers
from packed dependencies. Check the linkage in registered provider
headers yourself. A header can redirect a call or define a function
local to one C file.

```json
{"types":["bool","const uint8_t *","size_t","uint64_t","uint64_t *"],
 "functions":{"vive_read":[0,1,2,3,4]}}
```

Look up the exported symbol in `functions`. The first index selects the
return type in `types`. Each subsequent index selects one argument in C
declaration order. A borrowed byte slice, for instance, takes a pointer
and a length. Read the table from the library you call. Type indices are
local to that build.

The table and the C header use the same checked declarations. The table
covers the root package's ordinary out-of-line exports, including those
with inline definitions. For a product, snapshot or owner, it uses the
public typedef from the header. If several public names denote the same
type, it chooses the first in alphabetical order. The optional `aliases`
map points each additional public typedef to that first spelling. For
example, `{"vv_obj_Sheet":"vv_obj_Ledger"}` identifies two names for
one product.

To return a [C struct](../spec/SPEC.md#returning-a-c-struct), add
`value_roots = ["vive_read"]` to `[native]`. Call `vive_read` without
the trailing result pointer. On success read `out_value` from the returned
struct. A declaration with refusal results also exposes `refused` and
the named fields live on that exit. Names come from the public interface,
even when its implementation renames the slots. Prepared call sites and
bound calls for the same worker keep their status and pointer interfaces.
The signature table's `results` maps each returned struct's C spelling to
ordered `[member, type]` pairs. `objects` uses the same format for plain
`repr C` products and fixed arrays in the public declarations. An array
contains one member, for example `["data", "vv_obj_Pair [2]"]`. Nested
members use the same public type names as the prototypes. Use the header
for explicitly aligned products (`align` greater than one).

For a dynamic interface, `objects` includes the receiver and its method
table. A function pointer member's type is a row of indexes into `types`,
like an entry in `functions`. The result comes first, then the state
pointer and the remaining physical arguments in declaration order.
An input transfer names its canonical `struct` tag in the callback.
The `aliases` map binds each public transfer typedef to that tag's name.
Headers importing the same table under different names expose both sets of
carrier typedefs in either include order.
[Python can construct the table](../../python/README.md#implement-a-dynamic-interface)
from these rows.

`owners` lists the C carrier names for [opaque owners](#own-a-private-record-in-the-caller)
and [snapshots](#keep-a-value-after-its-store-changes), including snapshots
inside result structs. The target C compiler fills one row per name in
`vv_owners_packet_api`. Each row holds three `size_t`
values in order. They give the size and alignment of the whole carrier
and the byte offset of its live state. For `vv_owned_T`, that field is
the disposer pointer. For `vv_snapshot_T`, it is the `uint8_t` readiness
flag. The value starts at offset zero.
[Python uses this table](../../python/README.md#keep-a-vive-value-between-calls)
to allocate, lend and release a record without knowing its fields.
Use the header for other layouts and auxiliary entry points. For a public
`repr C` product, the same assertions check its size, alignment and field
offsets in C11 and C++. Defining `NDEBUG` leaves these checks enabled.
Hosts still have to honor the [native borrowing rules](../spec/SPEC.md#vc-013).

Set `members = "source"` in the declaring package's `[native]` table
to write `row.width` in C and C++. The default spelling is
`row.field_width`. The [naming rules](../../python/README.md#generate-c-for-an-existing-build)
also apply to source imports and packed libraries. Each field has one C
member. In C++17 or later, a structured binding such as
`auto &[width, height] = size;` gives references in declaration order.

When updating an older caller, use the names from the generated
header in declaration order. If the first field is `width`, replace
`row.f0` with `row.field_width` under the default policy. A name that
would contain `__` is escaped in both modes. Apply these changes to
nested C records too, then rebuild callers and libraries together.

`package emit` includes the tables in one separate C unit. It reuses
the declaring header of each owner. A change to a private layout
updates the unit even if the prototypes stay the same. Omit
`signatures` to leave the tables out of the build.

### Select standard modules

Use the same import for a standalone file, a package and the installed
wheel. In a package, select the modules under `[dependencies]`. A bundled
function keeps its defining module name even when another package reaches
it through a different SDK module. A source dependency and a compiled
archive can share that declaration.

```toml
[dependencies]
std = { modules = ["utf8"] }
```

The [text module](../tests/integration/packages/value_imports/lib.vive)
imports `std.utf8` and limits the byte count after validation. Run it
with the [complete manifest](../tests/integration/packages/value_imports/vive.toml).

<!-- vive:run -->
```sh
p=core/tests/integration/packages/value_imports
./vive package run "$p" --entry text.length --inputs hex:c3a9 1
./vive package run "$p" --entry text.length --inputs hex:c328 4
```

The first call returns 1. The second returns 0 because the bytes are
invalid UTF-8. `vive.lock` records the selected standard modules and
SDK revision under `std@1`. Dotted names under `std.` select the
installed library. Give local modules and dependencies distinct names.
To import a local namesake, quote its path, for example
`import "std/utf8.vive" as local`.

### Select a native standard module

Use the dotted module name after `std.` in the selection.
For example, `std = { modules = "byte_order native.crc32" }` selects two.
Native grants still use the full origin of each privileged declaration.
The [codec example](../tests/integration/packages/codecs/vive.toml) selects
the native IEEE CRC-32 implementation. Its caller supplies the initial and
final XORs to match the zlib convention.

```toml
[dependencies]
std = { modules = ["native.crc32"] }

[native]
trust = ["asm:std@1/native/crc32.vive"]
```

Choose one provider of `crc32_ieee_update` for the package graph.
`crc32` uses portable operations. `native.crc32` uses supported
instructions and falls back to those operations. On Linux AArch64 and
x86-64, [runtime selection](../tools/native.md#native-instructions-and-module-selection)
works with baseline compiler flags. Selecting the module
alone leaves assembly untrusted. Grant only the file you have reviewed.

For several files, group the grants by package version and authority.
The [rounding example](../tests/integration/packages/ambient/vive.toml)
grants two standard modules and a local one.

```toml
[native.trust]
"std@1" = "native/flushed_f32 ambient_f32"
"rounding@1" = "client"
```

Each value follows the same file naming rules as `sources`. For example,
`"asm:std@1" = "native/crc32"` grants exactly
`asm:std@1/native/crc32.vive`. Adding imports never extends a grant.
Use either the table or an array of complete origins.

### Group public procedures

Use one or more `[[exports]]` tables to name a set
of C symbols and select their [native placement](#compile-a-host-export-with-its-callees)
together. A manifest can use either this form or the flat `[exports]` table.

```toml
[[exports]]
prefix = "vive_packet_"
procedures = "read write"
local = true

[[exports]]
inline = true
[exports.aliases]
checksum = "vive_crc"
```

This exports `read` as `vive_packet_read`, `write` as `vive_packet_write`
and `checksum` as `vive_crc`. The default prefix is `vive_`. Alias values
are complete symbols. A group can contain both procedures and
aliases. The prefix applies to the final name component. For example,
`procedures = "io.read"` with the default prefix exports `vive_read`.
Each procedure and each C symbol must occur only once.

Use an array or a whitespace-separated string for grouped `procedures`.
Both forms preserve order. A multiline TOML string lets you put related
names on the same line.

Use `Commands::*` to export the procedures named by the keys of a
public `codes` declaration. Every key must name a public procedure
in the module that exposes the catalog. For example,
`net.Commands::*` selects `net.start` for the key `start`, even if
`net` reexports the catalog or the procedure from another package. A suffix selects optional workers. For example,
`Devices::*_open` selects the public `KEY_open` procedures that exist
for keys of `Devices`. Both forms use the group's prefix and placement.
They expand from the checked catalog each time you build or stage the
package, so changing a catalog changes the exports. The
[extension example](../../python/examples/cpython/vive.toml) uses both forms.

The optional booleans `local`, `inline`, `value_roots`, `call_sites` and `bound_calls` apply to every
symbol in their group, including aliases. The corresponding `[native]`
symbol lists remain additive. Source placement and authority still come
from `[native].separate` and `[native].trust`. Group order has no effect
on the generated units.

### Publish a standard C entry

For a host that expects its result in the C return value, select the checked
worker in `exports` and give the host symbol its C types. The following
declaration calls `vive_checked_advance` with three words and a word output slot.
It exports `void *offset(void *base, size_t step)` alongside the checked symbol.

```toml
[exports]
advance = "vive_checked_advance"

[native.c_abi]
offset = "vive_checked_advance(caller, void*, size_t) -> void*"
```

`caller` supplies an extra word from the physical caller's return address,
using the GCC/Clang builtins at the non-inlined entry. Omit it for ordinary
callbacks. The generator matches the C types to the checked worker's C
prototype before compiling a library or emitting its sources. `size_t`,
`uintptr_t`, `void*`, `const void*` and a `void(*)(void)` argument pass
through words. `int` and `unsigned` use 32-bit values. Fixed-width integers
keep their width and sign. The last pointer parameter of a value-returning
worker receives the result, initially zero. Refusal returns zero or null.
A `void` entry takes no result slot and discards the success bit.

The declarations appear in the generated header and are available to
granted C header bindings in the same package. Pointer validity and the
lifetime of a callback remain the host's responsibility. The root package
selects these entries for library builds and emission. See the
[round-trip client](../tests/integration/packages/native_exports.py).


### Mix Surface and Core procedures

List the files of a named module under `sources`. Each file can contain
ordinary functions and handwritten Core procedures. A `pub` declaration
is available to callers that import the module. The checker can use an
ordinary function's body to rule out a refusal. If a separate interface
declares the function, callers must handle both declared exits because
the implementation can change.

The [packet module](../tests/integration/packages/mixed/vive.toml)
has a Core caller, a Surface policy and a Core reader. It also has a
separate declaration file, so either language can implement the policy.

```toml
[[module]]
name = "packet"
interface = "interface.vive"
sources = ["reader.vive", "client.vive", "policy.vive"]

[exports]
"packet.accept" = "vive_packet_accept"
```

An `interface` is optional. Give each function in that file an ordinary
header without a body. It needs exactly one implementation in the module.
Here the private reader returns a word on success. A short input takes the
refusal exit. The public policy returns a Boolean.

```vive
fn read(input:bytes, index:word) -> value:word
pub fn valid(input:bytes, index:word):bool
```

A [Surface implementation](../tests/integration/packages/mixed/policy.vive)
names the live inputs in declaration order. A [Core implementation](../tests/integration/packages/mixed/reader.vive)
also names the vacant result slots.

```vive
implements valid(src, pos)
  match try read(src, pos)
    ok(value) => return value != 0
    err => return false
```

```vive
implements read in input index value?
  bytes.read value input index u32le ?
  return ok
end
```

Use the same procedure name in the declaration and either implementation
form. For example, ``implements `read-slot`(`source-buffer`)`` uses a
protected name for the function and its live input. After `in`, write Core slot names.
Names such as `src` and `pos` belong to the implementation. Callers
still use `input` and `index`. If the declaration opens `input(n):&Row`,
the name `n` in the implementation selects `src.n`.
If a result borrows `input`, the
implementation borrows `src` and the published result still names
`input`. Write `@input` in the declaration. A name introduced only
by the implementation, such as `@src`, is unknown there.
The shared declaration supplies the input modes, defaults, results
and required authority. If it promises `[deadlock_free]`, either
implementation must satisfy the progress check. A Surface body uses
the declaration’s arithmetic policy. For example, a shared
`pub fn next [wrapping](n:word) -> y:word` with
`implements next(x) => x + 1` returns zero at `word.max`.
Without a pin, the policy comes from the scope of the declaration.
Local types, named signatures and short calls use the Surface body’s scope. For example, if
`namespace api` declares `pub fn run(n:word):word`, write
`implements api_run(x) => step(x)?`. In `namespace lane` this calls
`lane_step` if it is visible, otherwise `step`.
Labelled instructions keep their own arithmetic rules. Until `end`,
labels such as `places:` and `signature:` leave the file’s defaults unchanged.
A private shared function is visible to the other files of its module.
The [implementation proof](../../proofs/lean/ViveProofs/Effects/Package/Implementation.lean)
shows why a later file cannot supply a second body for the same header.
The [relabeling proof](../../proofs/lean/ViveProofs/Effects/Package/Claims.lean)
identifies the frame and permissions carried into that body.

```sh
packet=core/tests/integration/packages/mixed
./vive package run "$packet" --entry packet.accept --inputs hex:01000000 0
./vive package run "$packet" --entry packet.accept --inputs hex:01 0
./vive signature "$packet" --entry packet.valid
./vive signature "$packet" --entry 'reader.vive#read'
./vive package calls "$packet" --entry packet.valid
./vive package inspect "$packet" --entry packet.valid
```

The full input returns `true`. The short input returns `false`.
Package and file calls with `--entry` use the same
[typed JSON format](../../surface/BUILDING.md#pass-inputs-to-an-entry). `signature` reports
the declared roles. Public call examples use the printed import and the
names it exports. With `import tools.meter`, the call can read
`invoke meter.step(%meter.State) else refused`. If that import omits a
required frame name, the example uses `(..)` to forward matching slots.
Use `file.vive#worker` to select a private helper
in the root package. The path names its implementation file relative to
the manifest. For a generated worker, name the file that instantiates it.
A local query keeps the declared labels and reports whether
any public name selects that worker. Type names hidden by parameters use
their module qualifier. Types without a public name show the defining
file and source name.

`inspect` shows the checked frame. In `calls`,
follow `roots` and each node's `calls` through `nodes[id]`. Its
`sourceName` and `origin` identify the procedure and its defining file.
For a procedure taking exclusive slices, `inspect` and `calls` select
the bounded worker. Use the published name, including any re-export alias.
`sourceSlots` relates local slot names to declared labels. For an
edited group member, the JSON `edits` key is the full path such as
`price.base`, even if the implementation names that place `acc`.

To share a layout, declare `pub frame State` in its defining file
and select it with `import device (State, step)`. With `import device`,
use `%device.State` or `%device.State.ready`. For a named module,
`import device.meter as gauge` gives you `%gauge.State`. A layout consumes
one argument in both source and packed dependencies. For a worker taking
`delta` and `%State`, `invoke step(seed, ..)?` passes `seed` and
forwards the group. The package contract lists the marker in
`frame.logical.formals` and its checked fields in `frame.slots`.
In `package interface`, look up the layout in the module’s `nominals`.
The matching `frame` row in `contracts.vocabulary` lists the defining
file, declared field types, exposed names and states, even if no worker
uses the frame. A private type alias can keep its name when its width
changes. Check each worker’s slots for the resolved types.
A re-export such as `State as Buffer` points to the same row.
Callers outside the defining file need the original group.
Same-named locals cannot supply its private fields. If a sibling
file also declares a type named `State`, keep one declaration private
or give the two public members distinct names. If a client reports
the conflict in a packed dependency, rebuild the provider’s archive.
[Checked import example](../tests/integration/packages/import_templates.py)

The [paired test](../tests/integration/packages/interop_policies.py)
switches to a [Core policy](../tests/integration/packages/mixed/policy-core.vive)
without changing either caller.

```toml
[providers]
"policy.vive" = "policy-core.vive"
```

The selected file takes the original file's role in `packet`. Its own
directory determines relative imports, and diagnostics refer to the
selected file. This rule applies to both `sources` and `interface`.
A packed dependency retains its public
contracts. Reference needs a checked body for every reachable worker.
When several archives supply the same worker, one copy of the body
suffices if their contracts agree. Use a published name such as
`--body packet.valid` or include every body with
`./vive package pack "$packet" --body '*' -o packets.vpkg`.
If a relay publishes the worker as `Amount`, pack the relay with
`--body Amount` or supply the original archive with the body alongside
the relay. The [import client](../tests/integration/packages/import_files.py)
exercises both routes.

### Name a dependency

Use a dependency's manifest key to select its root declarations. Append
the module name to select declarations from a named unit. Inside the
same package, use the module name directly. A file can select individual
members with `import packets.packet as wire (valid as checked)`.
Both `wire.valid` and `checked` address the same procedure.

An imported path must identify one module. For example, `a.b.c`
could name module `b.c` of dependency `a` or module `c` of dependency
`"a.b"`. If both exist, rename one dependency in `vive.toml`. The
`as` on an import changes only the local qualifier.

For two versions of a package, give each dependency its own name.

```toml
[dependencies]
old = { package = "packets", version = "1", path = "../packets-v1" }
new = { package = "packets", version = "2", path = "../packets-v2" }
```

`import old.packet as a` and `import new.packet as b` select different
declarations. If both keys later resolve to the same version and path,
both imports still work and refer to the same declarations. The
[scope proof](../../proofs/lean/ViveProofs/Effects/Package/Scope.lean)
traces each visible dependency to a manifest selection.
A public value type cannot share its name with a public procedure or
interface in the same module, even if they come from separate files.
In a source package the diagnostic points to the procedure or first
interface method and names the other file if it contains the type.
An inline [dynamic interface](../tests/integration/packages/interop_exports.py)
declares its receiver and methods together under one name.
If you export `pub type Counter = u16`, use a procedure name like
`make` to keep [`Counter(n)`](../tests/integration/packages/import_methods.py)
a conversion. In a client, use `import events as e (Event)` to keep
`e.Data(x)` distinct from the variant constructor `Event.Data(x)`.
Choose a qualifier distinct from each declared or imported value type and
interface name.
A re-export keeps the identity of the selected declaration.
Only direct dependencies are available by name. Re-exporting a nominal
type or a transparent alias preserves the type’s public inherent methods.
For example, a library can declare `pub type Item = Box` and a second
library can publish just `Item` as `Cell`. On a `Cell`, `row.read()` selects
the defining library’s public `Box_read`, even if the library keeps the
name `Box` private. A private worker stays private. Functions named
`Item_read` or `Cell_read` do not override the method. Use an explicit
method selection to change the target.

### Publish source templates

Mark the names consumers can use with `pub family`, `pub fragment` or
`pub signature`. List the file in `sources` just as you would a function.
A module can forward selected names with `pub import fields (Rows)`.
An imported `signature` can supply a whole `fn` or `proc` header.
Its types, defaults and exit masks come from the provider. Splicing with
`..Name` requires a nonempty input group. Each declaration generated by
a family has its own visibility.

```toml
[package]
language = "1"
name = "schema"
version = "1"
sources = ["rows.vive"]
```

Run `vive signature schema.vpkg` or pass the source package directory
to list its public templates. For a re-exported signature or fragment,
the query uses the publishing module’s names for declared input types.
For example, after
`pub import rows (StoreCell as Inventory, Update)`, the signature of
`Update` shows `Inventory` as the type of a `StoreCell` input.
In a fragment with `syntax T, input:T`, the query keeps the spelling
`T` because the caller supplies that type. With `input:T, syntax T=StoreCell`,
the query shows `Inventory` as the default for `T`. With an array
default such as `StoreCell[N]`, it shows `Inventory[N]` and leaves
the length parameter `N` for the caller.
The consumer checks the expanded operations
and their grants. Editing a template can require checking clients even
when their generated code does not call the provider. A packed template
retains its defining file’s bindings for nested invocations and closure
interfaces. For example, a literal `worker:Fetch := fn` uses the
template's `Fetch`, even if the client has another interface by that
name. A family can also generate an interface and its worker together.
The archive also retains the file’s import qualifiers. After
`import steps as row`, a literal `row.advance()` requires that export
from `steps`. Rename the qualifier if `row` should name a receiver.
A private helper in the defining file stays private to the provider.
An exported fragment can call its own resident edit or exclusive-slice handler.
The archive keeps the handler’s source signature and checked workers so the
client can select the same operation after the provider's source is removed.
With source available, `sourceProgram` replays typed calls inside the
handlers, including `slice.exchange` and `slice.swap`. `sourceResidentEdit`
checks that each retained edit adapter calls the handler selected in the
defining scope. The
[worker identity proof](../../proofs/lean/ViveProofs/Packages/Loader/Private.lean)
traces a renamed helper to its admitted declaration by file and name.

A caller can supply a different fragment explicitly. In this example
the default names a private fragment in the provider's file.

```vive
pub fragment Update(place dst, syntax operation=Increment)
  expand operation dst
fragment Increment(place dst)
  dst +%= 1
```

After `import counter`, `expand counter.Update(total)` uses the
private increment. `expand counter.Update(total, Increment)` selects
the caller's own `Increment`, even through another expansion.
A source or packed fragment preserves the scope of each private static
word and column. With a protected input `` syntax `pick`=Fees ``, an
inner `static pick := {pick}::Low + 5` reads the selected catalog.
Inside that block `{pick}` supplies the computed word. After the block
`expand use(dst, {pick})` passes the catalog to the helper again.
With `` syntax `pick`=Fees `` and `static for {pick} in [Other]`,
passing `` {`pick`} `` to a helper keeps the input. If the helper
uses it to read a private fee, the pin covers that fee in `Fees`.
Changing the unused fee in `Other` leaves the pin valid. Exchanging
the two braced spellings gives the same result.
The [source and archive example](../tests/integration/packages/import_templates.py)
also uses a supplied loop keyword and a private place named `pick`.
Each shadows the protected input only inside its own block. After
a private place named `catalog` leaves scope, `expand use(..)` can
again supply the input declared as `syntax {catalog}`.
Check a fragment’s own `references` before renewing its pin. A
statement call can select different types from those in projected
catalog rows. A helper can also select an imported numeric type or
byte format visible only in its own file. If it reads `L` then `R`,
check which declaration each name selects, even when both layouts
already appear in `referencedTypes`.
When a helper binds the same name as a private column in the calling
fragment, its defaults can read types and code members from either
module. If the helper declares a column through a supplied name
and forwards that column, the next default reads its newly selected
value. Before pinning the public fragment, review the `references`
and `constants` in its nested `expansions` and their layouts in
`referencedTypes`. The [name selection examples](../../surface/spec/SPEC.md#expand-declarations-at-compile-time)
show which file supplies a quoted type.
If `key` selects `One` and `{key}` selects `Fresh`, passing `key`
for `price` gives `syntax prior={price}` the earlier `One`.
Passing `key` separately for `prior` also keeps `One` when the
helper binds a new column through `price`.
Look for `Cost_One::N` in `constants` when a helper default reads
`Cost_{prior}::N`. If the caller can replace `One`, check the
member of each catalog that the caller can select.
Suppose a helper receives `First` for `` syntax `T` `` and binds
`T {T}` in one row to `i j`. Passing `{T}` to another helper for
`key` makes a default `Book_{key}::N` depend on `Book_j::N`.
Check that entry before approving a new contract.
If an exact hole selects a column or a fixed quoted input selects
the caller’s layout, the promise leaves unused layouts private in
both files. Suppose `static for {name} in [Now]` passes `{name}`
as `label` to a helper that uses `Cost_{label}` as an input type.
The template promises `Cost_Now`. An independent `syntax prior`
does not add `Cost_Then` to the promise. Passing `prior` to that
helper can make other types selectable.

An input can also supply a column's only cell. With
`syntax name, syntax side`, suppose `static for {name} in [prior]`
encloses `static for {side} in [Now]` and the helper receives
`Cost_{side}_{name}`. Supplying `Then` for `prior` selects
`Cost_Now_Then`. The promise includes it and excludes
`Cost_Then_Then`, even when both inputs receive `Slot`.

With `syntax {name}, syntax {side}`, a caller who gives the
first column the name `Now` lets `[Now]` read its cell. In that
case both holes can select `Then` and the promise includes
`Cost_Then_Then`.

In `Pair(dst,name,name)`, the helper receives the same input
as `a` and `b`. If it forms `Cost_{a}_{b}` before rebinding
either parameter, the two parts agree. The promise can include
`Cost_Left_Left` and `Cost_Right_Right`. It excludes
`Cost_Left_Right`. Passing `Pair(dst,name,peer)` with public
`syntax peer=name` allows that mixed pair because the caller
can override `peer`.

The receiving fragment can fill a hole passed as syntax.
If it selects a new column and passes that exact hole through a
helper, the earlier layout stays private. With a fixed `syntax key`
and a sole `static for key in [Now]`, passing `key` or `{key}`
selects `Now` for a plain type argument. If the caller binds
`` static for {`T`} in [Earlier] `` and supplies `` `T` ``, both
spellings keep `Earlier`. Check the selected layout before renewing
an older pin that omitted it or included both choices.
Also check any type with the same name as a captured place. If a
static column supplies that type to a helper’s annotation or
`sizeof` expression, the template approval includes it.
For a direct call with fresh literal keys such as
`static for k in [Spare,Peer,Spare]`, each distinct expansion
of a helper reading `sizeof<{x}>()` lists its own type. The
approval covers both types and execution still makes three calls.
If `` syntax `key` `` is fixed to `Left` and `{key}` selects `Right`,
passing `` {`key`} `` to a helper as `part` keeps `Left`. A default
that reads `{part}_Tag.extent` records `Left_Tag`. Edits to
`Right_Tag` stay private.
When a helper binds `{col}` to `j`, the bare input `col` can still
supply the caller's suffix. If `expand Read(dst,col)` passes it as
`book`, a default reading `Book_{book}::Buy` uses catalogs in
`Read`'s file. A caller supplying `col` can select `Book_col::Buy`.
The caller can also give a column the name of an unfilled hole.
Suppose a public fragment takes `` syntax `key`=Left ``, binds
`{key}` to `Right` and passes `` {`key`} `` through a helper.
If the caller supplies `part`, a nested helper that declares
`` syntax {`part`} `` still leaves `{part}` open. A default
that reads `{part}_Tag.extent` sees `Right_Tag`. With
`syntax kept={part}`, a later default reading `{kept}_Tag.extent`
sees the same layout. Check it before renewing the template pin.
While `pick := 3` is in scope, `{pick}` reads 3 in a value
expression. In `{pick}::Low`, the place’s spelling selects the
provider’s catalog named `pick`. The template reports that price
in `constants`. If the same selector occurs before the declaration
and again inside its scope, check the prices of both selected catalogs.
With `codes Names = Paid=1 Spare=2` and `codes Paid = Fee=6`,
`static book := nameof(Names,1)` and `expand use(out,book)`
let a caller's helper read `Paid::Fee`. Check the price in the
call's `constants`. If the helper can use `Paid` as a type,
look for it in `references`. With a public ordinal input in
place of `1`, either name can reach the helper. The template's
`constants` also show which number selects each member.
For example, `codes Names = Paid=1 Spare=7` lets an open `id`
select two labels. After `static name := nameof(Names,id)`,
`static for (tag,k) in [(name,0)]` copies the label into `tag`.
If you pass `tag` to a helper, the choices still come from `name`.
For `sizeof<Item_{tag}>()`, the report includes `Item_Paid` and `Item_Spare`.
The layout of `Item_Other` stays private.
If you use `` static for (name,k) in [(`name`,0)] `` instead,
the protected cell names `name` itself. A following
`sizeof<Item_{name}>()` selects only `Item_name`.
Two catalogs read with the same `id` supply one pair of labels
per ordinal. A guard on `id` can select a single pair.
In the first example, put `{tag}_Cost::Tax +% maskof(Flags,{tag})`
under `static if id != 7`. The report includes `Paid_Cost::Tax`
and the mask of `Flags::Paid`. The corresponding prices for
`Spare` stay private.
If a caller supplies `nameof(Labels,2)` to a public `static name`
and a helper takes that name as `syntax tag`, a label such as `Paid`
can still complete `Item_{tag}`. Check the alias in the file that
supplies `Item_`, even when the caller declares its own `Item_Paid`.
If `syntax labels` supplies the catalog in `nameof(labels,1)`,
the caller can make that member spell a name in your file. Check
the available types and catalog reads on the template itself.
If `static tag := nameof(labels,1)` supplies the first part of
`{tag}_Cost::Tax`, check the `Tax` prices in the file that binds
`tag`. A caller can supply a label absent from your default catalog.
The same review applies if you declare `syntax {labels}` or
`` syntax `labels` `` and write `nameof({labels},1)`. A bare
`labels` column leaves a declared `{labels}` input in scope.
With a plain `syntax labels` input, `` nameof(`labels`,1) ``
can still read a local catalog called `labels`. Check only the
selected member in that case.
With `codes Names = Paid=1 Spare=2`, the default
`static key=nameof(Names,1)` records `Names::Paid` in the template’s
`constants`. If you supply that expression to a helper, check
`constants` on the argument in its expansion. Exchanging the numbers
changes the selection even when both types are already in the review.
Renumbering `Spare` alone leaves this selection unchanged.
A static argument reads its catalog where you supply the argument.
The fragment that captures the word as `static` gives it a scope.
If a later helper accepts the word as `syntax key`,
`nameof({key}_Cost,1)` still looks in the capturing file.
`nameof(Cost_{key},1)` starts with a literal prefix, so it
looks in the helper's file. With `static key,syntax first=key`,
omitting `first` copies the captured key. Passing `first`
explicitly can choose a catalog from the caller. Any of that
catalog’s labels may select a type in the helper.
For instance, if `nameof(Names,1)` supplies `Paid` for `static key`,
check the receiving file’s `Paid` for `v:{key}` and the file’s
`Item_Paid` for `` v:Item_`key` ``. A plain `v:key` uses the
lexical type `key`. If the caller can supply the word, check every
layout it can name. In `nameof(Book_{id},1)`, a static `id=02`
selects `Book_2`. A syntax `id=02` selects `Book_02`.
If `static name := nameof(Names,id)` binds a body local, only the
selected catalog labels complete `Item_{name}`. If a fixed tuple
`(book,j,fees)` supplies `nameof(book,j)` to a typed call under
`static if j == 1`, only the enabled row contributes an ordinal.
For `[(Book,1,Fee),(Extra,2,fee)]`, overriding the syntax input
`fee` cannot change the second row’s `j`. If your old approval
charged `Extra` through that call, review and renew it.
The same rule applies if a helper receives the tuple list in an
argument. A guarded `static name := nameof({cell}_Cost,1)` and
`expand Read(dst,nameof({cell}_Cost,1))` both select the catalog
supplied by that row’s `cell`. Passing `cell` as a syntax input
beside the label keeps that supplier for a default such as
`n:word=word({arg}_Rate::Fee)`. Check both readings before renewing
an approval that missed the selected row or charged another one.
If the cell still takes its catalog from the caller, that catalog can
name a different type in the provider. A private helper can read the
width in its body or in a typed default. Check the offered types in
both cases, even when the provider’s own catalog omits that label.
If two enabled rows exchange labels, renew the approval. Their set
of types may stay the same even when the values change order.
A protected word can reach an omitted argument through several helpers.
For example, after `static {book} := nameof(Names,id)`, a helper's
`amount:word={book}::Fee` reads `Paid::Fee` in the file declaring
the default if the selected name is `Paid`. A literal `Paid` in
`static for {book} in [Paid]` supplies its own file's price.
A private caller can supply `{book}` even when the exported fragment
has no parameter of that name. Its public report includes each local
catalog with a `Fee` member that the caller can select. For an indexed
read such as `{book}::Fee[0]`, it includes each selected column type.
If `static if id == 1` encloses the word and `id` is a static input,
only ordinal 1 supplies that arm. A later binding of the same word
replaces the earlier selection. With `syntax id`, the caller's
operators can change how the condition or ordinal groups. Supplying
`1+0` to `id * 2` gives 1 through syntax and 2 through a static capture.
In a declaration family, check **where you bind the name**.
For `` family Bill(name,apply,`labels`) ``, suppose the generated
function reads `nameof({labels},1)`. Inside `static for labels in [Names]`,
the catalog still comes from the quoted input. Writing
`` static for `labels` in [Names] `` selects `Names` instead.
With `static book := nameof(Names,1)` inside an emitted
`pub fn name()`, an operand `book` can select your file’s
`Paid`. With that binding before the heading, the complete
name belongs to the file that instantiates the family. Review
`Names::Paid` for that binding and the selected type or
catalog in the instantiating file.
In that position, `{book}` and `{book}_rate` use the same
file as `book`. With `Local_{book}`, your file supplies
`Local_`. With a fixed catalog and ordinal, check the
provider's selected name, such as `Local_Paid`.
Review changed dependencies before replacing a draft pin.

For `Fee_{kind}_{(n)}::At`, an open `kind` can name several
catalogs. With `static n := 0`, only names ending in `_0` apply.
If a loop binds `i` to 0 and then 1 and assigns `static n := i`,
`Fee_{kind}_{(n+i)}::At` selects suffixes `_0` and `_2`.
Both operands come from the same row, even when a syntax argument
names the loop column. If the member is `{field}_{(i)}` and `field`
is `At`, review `At_0` in the first catalog and `At_1` in the second.

A loop can reuse a static input’s name. In a row with `i` equal to
0, `static earlier := i` keeps 0 across `static i := 1`.
If `static later := i` follows, `static if earlier != later`
selects that arm. Review the code it reads even if the caller
omitted `i` or a helper forwarded it.

If a helper loops over `static for i,key in [A,A,B]` and reads
`Fee_{(i)}::{member}` with `Last` for `member`, check all three
prices in the call's `constants`, from `Fee_0::Last` through
`Fee_2::Last`. Each occurrence of `A` has its own position.

In `static for op in [read callback]`, the two calls to `op(x)`
use the template's `read` and the supplied `callback` respectively.
The first part of a generated name determines its scope. For
example, `{op}_native(x)` uses the scope of the selected cell. A fragment
or declaration family can read its own private codes and static tables.
This includes a `static for` that emits procedures or contributes rows
to a projected catalog. Pass a
family or table name as an argument to use the client's selection.
If `syntax a` and `syntax b` both supply the name `Index`, a row under
`static for {a} in [Index]` can read three different catalogs.
`a::A` reads the first input, `{b}::A` reads the second, and
`{a}::A` reads the catalog selected by the loop. Each keeps its
selection when you pass it to a helper that writes the row.
The resolved braced name `{Index}` also reads the selected catalog.
If a helper receives `{a}_Tag` as `key` and `{a}` selects `Base`,
a loop binding `{key}` also binds `{Base_Tag}`. Bare `key` still
names the supplied `Base_Tag` catalog. If the row selects `Cost`,
a projected member that reads `{Base_Tag}::A` records `Cost::A`
in the public template, even when another helper writes the member.
Editing an unused `Base_Tag::A` leaves its approval unchanged.
If a local helper reads `` `pick`::N `` and receives `A` or `pickX`,
look for `A::N` or `pickX::N` in its `constants` under `expansions`.
When a syntax default copies a quoted input, check the nested
helper's `constants` in `expansions`. If `{key}` selects `j` in
`word(Book_{key}::N)`, the pin covers `Book_j::N`.
If two caller columns supply `w,z` to `word(Book_{a}_{b}::N)`
in that body, check `Book_w_z::N`. An adjacent literal such as
`word(Quiet::N)` stays private.

Suppose a fragment passes `{key}` from `static for {key} in [Right]`
to a private helper as `root`. The helper defaults `syntax key=root`
and loops over `static for key in [Left]`.
If it passes `{key}` to a helper whose default reads
`word({key}_Offer::Price)`, check `Left_Offer::Price` in the
supplying module. Editing only `Right_Offer::Price` leaves this
closed call’s approval unchanged.

If a caller supplies `(lhs,rhs)` to a loop over `[(Low,High)]`,
a member can read `{Book}::{Kind}`. Passing `Book,Kind` selects
`Low::High`. Reversing the names selects `High::Low`. The
template records both prices. Neither `Low::Low` nor `High::High`
can supply that member, since `Book` and `Kind` are distinct names.
The same review applies when another helper reads the two names
in its body or in a default that the call omits.

A skipped call still resolves its helper and input types. For example,
`static if go == 1` can guard a call with an omitted price. Passing
a fixed `0` keeps the price private. If the public fragment instead
forwards `syntax ready=0`, the caller can supply `1`. Check the price
in that case, even if your own call omits `ready`. A longer list
can likewise enable a test on a later row index.

Suppose `Rows` passes each `index,item` from a fixed catalog
to a helper that calls `Read(dst,item)` under `static if {index} == 1`.
If `Read` takes `syntax key` and defaults `amount` to
`word(Fee::{key})`, check the second member of each catalog
passed to `Rows`. Two catalogs with the same members in different
orders can select both `Fee::small` and `Fee::rows`. Changing either
price requires a new pin. A one-member catalog never reaches `Read`.

A name in a supplied row keeps its original scope. For example,
if an imported helper receives `[(prior,Low)]`, the argument
`prior` and the literal `Low` can name different private catalogs
both spelled `Low`. The file that supplies `{Book}` determines
the price of `{Book}::{Kind}`. A qualified row read can name
its selecting column even when there is only one supplier. Review
and renew an older approval if its entry changed from `Low::Low`
to `Book=Low::Low`. When two other files supply
`Low::Low` in one expansion, look for `Book=Low::Low` and
`Book.1=Low::Low` in `constants`. The suffix distinguishes the
supplying files within this expansion.

A helper can receive a static name from another file as input `a`.
If `nameof({a}_Cost,1)` selects `Paid` in that file’s `High_Cost`,
check `a=High_Cost::Paid`. A local `nameof({b}_Cost,1)` can select
`High_Cost::Spare`. Swapping those two labels can change the width
each input supplies. Review and renew any approval whose price
gained the input name.

When a row supplies `` `Low` `` and `` `High` ``,
`{Book}_Price::Tag_{Kind}` selects `Low_Price::Tag_High`
in the file supplying `{Book}`. In a byte splice,
`({Book}_Data::Tag_{Kind}.text)` uses the same supplier.
In `static if {Book}_Price::Tag_{Kind} == Bias::Mark`, the first
price comes from the supplied column. The helper's own file supplies
`Bias::Mark`. Changing either selected value requires a new approval,
even when the helper declares its own copy of the first price.
The same holds when another fragment receives both operands as
syntax inputs and compares them in its own guard. A fragment
receiving the two name components as protected inputs can write
``static if `a`_Price::Tag_`b` == Bias::Mark``. The review keeps
the first input’s supplier even when both files spell the price alike.
When `row` receives `Gate::On`, passing `({row}.cost + 0)`
to another fragment’s guard selects the original `Gate::On.cost`.
If `field` defaults to `cost`, `({row}.{field} + 0)` keeps that
selection. With a protected input ``syntax `suffix`=st``,
`` {row}.co`suffix` `` selects `cost` too. Changing an unused field
of the same member leaves the approval valid.
A private column named `` {`suffix`} `` replaces that exact hole.
It leaves the protected component in `` {row}.co`suffix` `` bound
to the input. If `field` is plain, a column named `` `field` ``
likewise leaves the supplied `{field}` in `{row}.{field}` intact.
With `syntax sep=::` and `syntax dot=.`, a guard reading
`{Book}_Price {sep} Tag_{Kind} {dot} cost` selects the same field as
`{Book}_Price::Tag_{Kind}.cost`. Passing that expression to a helper
keeps the catalog and its supplier in the approval. If the buyer can
override a default separator, another branch can also use that input
as a member name. Review the members selectable in that branch.
A whole operand can contain more than the separator. In
`({Book} {op} {Kind})`, supplying `::Later+Fee::` reads `Later`
from the supplier of `Book`. The new `Fee` belongs to the buyer.
Likewise, in `({Book}::{Kind} {op} rank)`, the buyer can supply
`.weight+Fee::Item.` to read the provider's `weight` and the
buyer's `rank`. An open approval covers the eligible provider
members or fields even when the default chooses a different one. A fixed
operand prices its actual selections. If a private helper supplies
the whole expression as a default, the new `Fee` belongs to that helper.
If a public input defaults to `::Later+Aux::`, omitting it selects
the provider's `Aux` member. Writing the same expression at the call
site selects the buyer's `Aux`. The approval covers the provider's
default and its eligible choices for the first member.
A replaceable name in one row leaves the other rows fixed. In
`[(Fee,which,A),(Tide,Item,B)]`, a caller can choose `Spare` for
`which`. With `op=.`, the guard `{Book}::{Kind} {op} rank` covers
`Fee::Spare.rank`. It still reads only `Item` from `Tide`. A
helper receiving that whole guard expression keeps those suppliers.
A same-name catalog in the helper contributes only its own reads.
If the catalog comes from `book=Fee`, forwarding `book` as
one cell keeps the default’s supplier. A relay that writes a
different cell as `A_{side}` supplies its literal prefix. The
helper reading the list supplies neither catalog.
If a helper receives these columns as `` syntax `a`,syntax `b` ``,
check `` `a`_Price::Tag_`b` `` and `` (`a`_Data::Tag_`b`.text) ``
against that supplier’s catalogs.
In a helper with `syntax a`, a private `static for a in [Low]`
leaves `{a}_Price` bound to the input. A column named `{a}` replaces
that hole. For `` syntax `a` ``, the protected input in
`` `a`_Price `` survives a column named `` {`a`} ``.
With `` syntax {`b`} ``, a nested column `` `b` `` leaves
`Tag_{b}` reading an enclosing `b` or `{b}` column.
In a catalog declaration, `static for {Book} in [Low]` around
`static for Book in [High]` selects `Low::Buy` for `{Book}::Buy`.
Also check `byteSplices` when a helper reads `(piece.text)`.
If `piece` defaults to a member, the review includes that member’s
bytes even when its numeric value stays the same. The same rule
applies if a later argument or default uses `piece.text`.

If the helper also declares `syntax Book=Cost`, its input already
owns `{Book}`. Passing `(Book,Kind)` as the tuple leaves that
input bound to `Cost` when the caller omits it.
That input belongs to this helper. Suppose it calls
`expand Row({Book}::{Kind})`. The explicit price comes from
`Cost`. If `Row` has no `Book` input of its own, an omitted
`syntax piece={Book}_Code::{Kind}` in `Row` uses the enclosing
row’s `Book` column and its supplier. The approval includes
both selections.

If a statement fragment selects `Fee::{k}` inside
`static for k in [a,b]`, check `Fee::a` and `Fee::b` in its
`constants`. The same applies to `static for k in Labels` with
`codes Labels = a=0 b=1`. Both prices belong to the approval even
when the fragment takes only an output place. A literal such as
`Fee::spare` on the same line can change the result without
changing the approval.

A syntax input can also supply an iteration keyword. With
`syntax separator=in`, `static for i,k {separator} [a,b,off]`
and an inner `static if i < 2` select `Fee::a` and `Fee::b`
for `Fee::{k}`. Check both entries before renewing an older
approval. The filtered row alone adds no `Fee::off` requirement.
If `static {cmd} k in [A]` reads `sizeof<Lane_{cmd}_{k}>()`,
`for` selects `Lane_for_A` and `expand` selects `Lane_expand_A`.
Review both layouts. If the header uses `i,k in [A,B]`
and the body runs only for `i == 0`, changing `Lane_for_B` does
not require approval for this read.

If a helper also reads `word(Fee::{k})` in that row, review
`Fee::A` and the layouts reached for `A` together. Passing the
list and keyword separately still excludes `B`.

In `static for i,k in {items}`, `i < 0` never selects a row,
even if the caller supplies the list. A later `static i := {delta}`
can shadow that ordinal. Test the new word using its own value.

In `Lane_{tag}_{label}`, the caller can supply `tag` while
`nameof(Names,id)` supplies `label`. If `Names` lists only `Paid`
and `Spare`, `Lane_One_Other` stays private even when the caller
chooses both `tag` and `id`.

With `syntax seed,syntax op={seed}`, callers can override `op`.
For `static {op} i,k in [A,B]`, an `i == 0` guard and
`sizeof<Lane_{seed}_{op}_{k}>()`, passing `while,for` selects
`Lane_while_for_A`. The second row stays excluded.

A filter such as `static if Fee::{k} < 6` also reads a price.
Check the members selected by the rows that reach this test.
An earlier filter can skip the test entirely.

A replaceable separator opens more choices. Suppose the fragment
has `syntax glue=::` and reads `word(Fee {glue} {k})` for rows
`a` and `b`. A caller with its own `Fee` can pass
`::off+%Fee::`. Both rows now read the fragment’s `Fee::off`.
The second `Fee` belongs to the caller. A suffix can also
finish a read. For `word(Fee {suffix})`, a caller can pass
`::off`. Review the selectable members and fields of the
fragment’s catalog before renewing its approval. If the separator
default introduces another read, review that read at the default’s
site. A wrapper that always passes `::` to a private helper keeps
the filter’s selection of `a` and `b`.

In `Fee{part}End {glue} base`, `part` completes one catalog name.
Only `glue` can supply the separator. Quoting the component
preserves this distinction.

Suppose `Quote` passes `Fee` and `Labels` as `book` and `keys`
to a helper in another file. Its `static for item in keys` selects
members from `Quote`’s `Labels`. If that catalog contains `rows`, then
`word(Fee::{item}) *% 10 +% word({book}::{item})` reads `Fee::rows`
in each file. A helper input `syntax rows=left` leaves that member
name unchanged. In the helper expansion, check `Fee::rows` for
its own catalog and `Fee=Fee::rows` for the supplied one. Changing
either selected member requires a new approval.
This also holds if `Quote` accepts `syntax rates=Fee` and
passes `{rates},Labels`. Review both prices even when they are
equal. If callers can replace `Labels`, include the entries they
can select by supplying a different list.

A list default can depend on an earlier input. With `static tag,
syntax cells=[tag]`, forwarding `nameof(Keys,2)` can make the cell
spell `High`. If the helper reads `{cell}_Cost::Value`, review its
own `High_Cost::Value` and the other names that `tag` can select.

A list can pass a field of a defaulted member. With
`syntax col=high,syntax src=Rate::Item`, the cell `src.{col}`
can read `Rate::Item.low` when a caller supplies `low` and omits
`src`. Review the selected fields in the helper input’s `constants`.
If the helper tests another column, check which list positions
survive before reviewing those fields.

An omitted tuple also keeps earlier selections. With
``syntax `name`=Original, syntax fields=({name},Other)``, the first
column is protected. Inside a helper that binds `{fields}` to
`[(Pick,Spare)]`, `Original::Fee` still reads the lexical catalog
`Original`. If the default instead uses ``(`name`,Other)``, the bare
column supplies `Pick`. A provider that makes both calls reviews
both prices, even if the helper receives the same letters.
A fixed argument such as `{Name}` can itself name a column.
Reading that argument as a catalog selects the column’s price.
An adjacent list such as `[Then prior]` can supply two scalar
rows or one pair. Suppose `syntax {x}` receives `Now` and
`syntax prior` receives `Then`. Inside `static for {x} in [Then prior]`,
a later `static for {y} in [Now]` can read the current value of `x`.
`Bid_{y}_{x}` can therefore select `Bid_Then_Then`. The same choice
reaches `Bid_{y}_{x}.max` in the body or in a helper operand. With the loops
reversed, the outer `[Now]` is read before `x` binds a column.
This order also applies when `syntax words=[Then prior]` supplies
the list to `static for {x} in words`. If the later loop binds
`(y,z)` to `[(Now,Zero)]`, its first field still reads `Now` in
the scope of the earlier scalar column.
Passing a binder to an unused syntax input leaves the
other arguments’ suppliers unchanged.
If the helper binds a tuple, the names it receives must still be
distinct after the enclosing loop selects its row. This also applies
when one syntax input supplies the whole tuple, including names
assembled from earlier selections such as `({a}_Tag, Tail)`. For example,
`expand Row(a, (a, Tail))` passes the earlier `a` as the first input.
Binding the pair in `Row` leaves that input unchanged. The same
holds for `expand Row(Base_Tag, (Base_Tag, Tail))` and for a
protected spelling such as `` `Base_Tag` ``. Write `{Base_Tag}`
to read the new row's selection in `Row`.
With `syntax {a}` and `syntax earlier={a}`, a private
`static for a in [Index]` makes `{a}` select `Index` in the loop body.
`earlier` keeps the original input. After the loop, `{a}` does too.
A generated procedure can read a sibling code family or table from its
own `instantiate` even if the provider has a declaration of the same name.
Inside `static for kind in [codes]`, the heading `{kind} Keys = x`
supplies `x` to a later loop over `Keys`. If that loop reads `Fee::{item}`,
the [template review](../tests/integration/packages/import_contracts.py)
includes `Fee::x`. If the caller supplies `kind`, the review follows
the possible members or fields of `Keys` as well as the provider's
collection. A modifier such as `mobile` preserves the selected
declaration's field types. A sibling `static table Widths =` supplies
its generated rows when the review can compute them.
[Standard field templates](../../surface/SYNTAX.md#visit-and-copy-record-fields)

### Share a private helper across modules

A family can generate a private helper in each importing file. In
`arithmetic.vive`, export the family and keep the generated function private.

<!-- vive:check -->
```vive
pub family Sum(name)
  fn name(x y:f32):f32 => x + y
```

The consumer selects the family and chooses its local function name.

```vive
import "arithmetic.vive" (Sum)
instantiate Sum(add)
pub fn run(x y:f32):f32 => add(x, y)?
```

The loader follows this relative import without a separate manifest
entry. Each private instance belongs to the consuming file, where the
C compiler can inline it.

An outer row can name the table of choices for its inner loop.
Here `prefix` gets widths 1 and 2, and `suffix` gets widths 4 and 8.

<!-- vive:check -->
```vive
static table Short
  1, 2
static table Wide
  4, 8
static table Groups
  prefix Short, suffix Wide

family Offset name amount
  fn name(x:word):word => x +% amount

static for group sizes in Groups
  static for size in sizes
    instantiate Offset offset_{group}_{size} size
```

This defines `offset_prefix_1`, `offset_prefix_2`, `offset_suffix_4`
and `offset_suffix_8`. A `static codes` declaration or a procedure
can use the same two loops to build an index or call the generated
functions. The [package example](../tests/integration/packages/interop_templates.py)
reorders an imported table and exercises the rebuilt index.

A row can supply a standalone infix operator. After substitution,
the expression uses the operator's usual precedence. Use a numeric
operator in a local update by writing its name before `=`. Here
`mix(4)` returns 22.

<!-- vive:check -->
```vive
static table Steps
  +% 1, *% 2, ^ 3

pub fn mix(n:word) -> result:word
  result = n
  static for combine amount in Steps
    result combine= amount +% 1
  return result
```

For a few fixed fields, writing out the operations can be shorter.
When several procedures need the same calculation for each field,
derive it once with `static table Name =`. In the
[byte-pixel example](../examples/byte_pixels.vive), changing a channel's
width updates both the encoder's guard and the decoder's mask.

<!-- vive:check -->
```vive
static table Fields
  red 5 3, green 2 3, blue 0 2

static table Masks =
  static for channel shift bits in Fields
    static mask := (1 << bits) - 1
    (channel, shift, mask)

record Pixel ..Fields:u8 derive copy forget
```

`Masks` has three rows with masks 7, 7 and 3. `Pixel` takes its
field names from the first column of `Fields`, so changing the order
also changes the native record layout. Neither `Fields` nor `Masks`
uses runtime storage. The decoder uses `tabulate 256` to store the
result for each input byte. Run `vive run core/examples/byte_pixels.vive demo`
from the repository root to decode and re-encode 213.

### Tabulate an indexed value

A unary function can compute a table of its first results at build time.
The count can be a decimal integer or the length of a code family.

<!-- vive:check -->
```vive
codes Tile = Center Left Right Top Bottom
pub record Point x y:i16 derive copy forget

pub fn origin(index:i32):Point
  tabulate Tile::*.len
  return Point(i16(index) - 4, i16(index) + 2)
```

Reference runs the checked function for indices 0 through 4. Each run
must succeed. The native worker reads the resulting immutable points
at those indices and runs its usual body for other inputs, including
negative indices. The result can be an integer, a boolean or a product
of these values, including nested copyable records and fixed arrays.
Helpers use these same types, can borrow them by shared reference
and must supply a checked body.

An inline export can read the same table as the compiled worker. The
package defines the array once. Include the generated header and link
its matching library, even when every call is inlined.
When a caller imports a copy of a worker, its provider keeps the data.
Editing the caller then reuses the provider's compiled table.
When all readers and the definition belong to one C translation unit,
the data can stay private to that unit.

For example, a procedure can take a byte and return a record for each
possible input.

<!-- vive:check -->
```vive
pub record Parts high low:u8 derive copy forget

pub fn split(code:u8):Parts
  tabulate 256
  return Parts(code >> 4, code & 15)
```

Every `u8` indexes a row, so the caller can load it directly. Editing
the computation rebuilds the array. If the interface stays the same,
the caller can keep its compiled code. For a partial table such as
`origin`, the generated header may also contain the ordinary body.
Changing that body can require recompiling the caller.

If a guard rejects every index outside the table, the worker can return
that refusal directly and omit the initializer. For example, with
`tabulate 256` and a word index `i`, `guard i < 256` rejects the
entire remaining range. If the guard allows `i == 256`, the worker
keeps the ordinary body. The [range proof](../Vive/Core/Reference/TableDomain.lean)
also covers a guard on a copy of the index. The [checker](../Vive/Core/TableDomain.lean)
follows long paths to the guard without adding a stack frame per instruction.

When such a table returns a fixed array of scalars, a native caller can
read its elements directly from the selected row. The compiler checks
that the result stays local and each element loan ends immediately after
the read. For example, a byte can select a single entry in a table of
256 decoded values. The row and element indices each keep their bounds check.

The same rule applies to a word updated in place. For example,
`tabulate u8 128` stores each successful result in one byte. A
`guard i < 128` before the first write proves that a miss leaves
`i` untouched. The compiler evaluates the body when it emits the
provider. Editing a helper used only to fill that array rebuilds the
data without linking the helper into the program. If an initializer
calls another tabulated procedure, the compiler keeps the ordinary
path to validate each declared prefix.

On a first build, a table can call a separately compiled helper through
a fragment or another procedure. Once the source declarations are
available, the package compiler requests missing checked bodies along
those calls from the selected dependencies. It combines matching
declarations and checks the package as usual. Later builds track edits
to those bodies. If required declarations are missing, the builder
retries with a broader set of dependencies.

See the [initializer rules](../spec/SPEC.md#computed-tables) for index
and evaluation bounds and the [package tests](../tests/integration/packages/native_tables.py)
for direct and indirect C++ calls across an edit.

### Compute a shared byte array at build time

Use `[data]` for fixed lookup tables that a Vive procedure can generate.
The package owns the bytes. A Vive worker reads them directly and the
public header gives C and C++ the same array.

```toml
[package]
language = "1"
name = "levels"
version = "1"

[data]
vive_levels = { size = 17, init = "fill" }

[exports]
lookup = "vive_lookup"
```

In `lib.vive`, write the initializer as an ordinary function.

```vive
places: word

pub fn fill(edit dst:mutbytes)
  for i in 0..dst.len
    dst[i] = 2 * i

pub fn lookup(i) -> level
  static bytes vive_levels as levels
  return levels[i]
```

Run `./vive build DIR --kind static --header levels.h`. The header
declares `extern const uint8_t vive_levels[17]`. The last byte is 32.
The symbol has one definition even when readers are inlined into hosts.
Use an ordinary C identifier with a library prefix to avoid collisions
with native code. A data-only library can omit `[exports]`.

The public initializer takes one `mutbytes` view and retains it on both
exits. It runs in Reference on a zero-filled destination. A refusal,
fault or allocation attempt fails the build. Use explicit byte order
for multibyte values. Native providers, parallel dispatch and
alignment-dependent object views cannot supply the bytes. The evaluator
runs no target code.

An initializer may read other data symbols if the dependencies are
acyclic. The build reuses the result while the checked initializer,
its dependencies and the size are unchanged. Changing only the
contents rebuilds the data object and relinks. A `.vpkg` carries the
finished bytes, even if the initializer body is omitted.

A package that forwards a dependency’s data preserves the original owner.
If several paths bring in the same table from source or archives, the build
shares one definition when the owner, declaration and bytes agree. Repack
stale archives if the copies disagree. Different owners need distinct C
symbols, even for identical bytes.

The [chained example](../tests/integration/packages/data/lib.vive)
and [its manifest](../tests/integration/packages/data/vive.toml) also
work with `python -m vive.stage`. Its timing report gives the number
of initializers evaluated and the time spent on package data.

For a large application, put the table and its initializer in a small
dependency. An edit confined to the initializer can then skip checking
the application. If a hot loop also computes individual entries, use a
[private helper family](#share-a-private-helper-across-modules) in both
places. This keeps one formula in source and lets the C compiler inline
it in the loop. Editing the formula updates both the table and the loop.

### Share integer codes with a C or C++ caller

Declare the names in order. Values start at zero and continue across lines. Use `pub` on the family to share its codes and lookup with other files. A generated family or table uses `pub static codes` or `pub static table`.

<!-- vive:check -->
```vive
pub codes Color c lookup read_color = Red Green Blue

pub fn is_blue(tag:word):word
  match tag
    Color::Red | Color::Green => return 0
    Color::Blue => return 1
    _ => fail
```

In an indented logical procedure, `Color::Blue` means the integer literal 2. It also works as a family argument. `Color.Blue` still denotes field access. The constants do not declare a storage type or constrain the values in an integer field. Publish a family with `pub codes`. After `import palette as p`, use `p.Color::Blue`. Select `Color` explicitly to use its short name. Two files can publish different families called `Color` under distinct qualifiers. C macro names must be unique across the linked sources.

You can pair the codes with a storage type. After `import palette (Color)`,
write `type Color = u8`. A parameter `c:Color` takes a byte. `Color::Blue`
still gives 2, and a column `tint:u8<Color>` can use `Blue` as its value.
You can also select the type and declare the codes in the importing file.
With `pub import` and a public local declaration, callers select both under
one name. If `palette` also declares a file-local `type Color = u8`,
its `pub codes Color` still publishes just the family. The [palette client](../tests/integration/packages/import_types.py)
does this with source and packed dependencies.

Public variants, including sealed variants, share their visible case
ordinals through package dependencies. For example, after importing `std.result (Result)`,
test `reply.tag == Result::Err` without consuming `reply`. This works with
both source and packed dependencies. When a provider reorders its cases,
the package cache refreshes these ordinals even in a client that never
constructs a value of the variant.

Use `u32[Color::*.len]` for one slot per member. Here the array has three slots. You can also use a positive member value as the length. For example, `u32[Color::Blue]` is exactly `u32[2]`. When the tags have gaps, a member’s tag may exceed the last slot of a member-count array.

In an imported template, each name in an array length keeps its scope.
Suppose the template defines a three-member `Color` and the client
passes its own two-member `Color` for `Tags`. The array
`u8[Color::*.len + Tags::*.len]` then has five elements. To use the client’s
family in both terms, write `Tags` in both places.

For a wire format, assign values with `Name=number`. Each bare name takes the next value. Both names and values must be unique within a family. Values must fit an unsigned 64-bit word. An explicit value may be decimal or hexadecimal.

<!-- vive:check -->
```vive
pub codes Event c VIVE_CODES_EVENT
  Start=0x20 Pause Resume
  Stop=0xff

pub fn event_count():word => Event::*.len
pub fn known(tag:word):bool => tag in Event::*
pub fn boundary(tag:word):bool => tag in Event::[Start, Stop]
```

If a public fragment uses `tag in Event_{kind}::[Start, Stop]`,
the template approval includes those two values for each family the
caller can select. With `Event_{kind}::*` it includes every member.
With `Event::[{item}]` it includes the values the input can name.
The same selection in `maskof` reports individual bits. For example,
with `codes Flag = Ready=5 Busy=2`, look for `Flag::Ready.mask` with
value 32 when reviewing `maskof(Flag, {item})` for `item=Ready`.
A mask with no member arguments reports every selected bit.
Passing a test or mask as an operand or default also selects its values.
A guard in a `static codes` declaration selects its rows.
Review its mask even for an unconditional member such as
`maskof(Flag, Ready)`. A separate literal test or mask confined to a procedure
body stays private.
Use `./vive package contract DIR --entry NAME` to inspect the selected
values before renewing an approval.

`Event::*.len` is the word literal 4. It counts all members even if the tags have gaps or a member is named `count`. It also works on projected and imported code families. A local value named `Event` keeps its usual field or length access.

`known` returns true for 32, 33, 34 and 255. `boundary` returns true only for 32 and 255. Each C macro row and each successful name lookup returns the assigned value. For sparse codes, a string table in declaration order cannot be indexed by that value.

Use `nameof(Event, tag)` in a logical procedure to read the exact spelling as immutable bytes. For example, 255 selects `"Stop"`, while 35 refuses. This works with imported families and requires no C macro or `lookup` declaration.

```vive
pub fn event_length(tag:word):word
  text := nameof(Event, tag)
  return text.len
```

If record fields double as external keys, use `nameof(row.field)` for the
immutable byte spelling. In `static for field in [low, high]`, the call
`emit(nameof(row.{field}), row.{field})?` visits those fields in the written
order. Only the second argument reads the field value. The spelling must
name a visible field even when the record comes from an archive.

### Generate declarations and calls from the same rows

Write the member list once. A declaration loop can specialize a worker
for each member. A loop inside a procedure can generate the matching
calls from that same list.

<!-- vive:check -->
```vive
codes Color = Red Green Blue

static for name in Color
  fn shade_{name}(sample:word):word => (sample & 255) << (8 * Color::{name})

pub fn shade(tag sample:word):word
  static for name in Color
    if tag == Color::{name}
      return shade_{name}(sample)?
  fail
```

For `Green`, the worker shifts the low eight bits of the sample left by
eight. Both loops expand in declaration order. A literal list such as
`[Red, Blue]` selects a subset. Use braces to insert part of a name,
as in `Color::Dark{name}`.

Use `static for i in ..4` to select 0, 1, 2 and 3, or `1..4` to
start at 1. The bounds must be nonnegative integer literals after
substitution. A start at or above the limit emits no rows. The same
selection works in `static expand` inside a procedure.

To bind several names, give each row one cell per name. A comma
separates rows, and the opening bracket can end the first line.

<!-- vive:check -->
```vive
static for name bias in [plain 0, raised 2]
  pub fn {name}_level(x:word):word => x + bias
```

Here the two workers are `plain_level` and `raised_level`. Use the
same grouped names inside a procedure with `static for` or `static
expand`, or when selecting rows from a named family. Write a single
`_` for each ignored cell. For parenthesized binders, write the rows
as tuples, e.g. `static for (name, bias) in [(plain, 0), (raised, 2)]`.
These row boundaries also apply when an outer column supplies a loop
keyword. Naming an outer column `in` leaves the inner separator in place.
If the outer `sep` supplies `in`, then `static for name sep sep [A 7]`
reads the separator from the outer row and binds `sep` to 7 in the body.
If `tail` supplies `n`, then `i{tail}` can introduce the collection even
when `i` names an inner column. A place declared as `i{tail}` stays private.
For a list, range or named collection, the indented loop body accepts
whitespace-separated calls such as `plus edit dst bias ?`.
Inside the loop, `x in [0 bias]` tests two integers even
when the row supplies a signed or typed constant for `bias`.

A statement table can select places as well as names. For example,
`static for src dst in [rows[i].start rows[j].end]` substitutes both
paths into each use in the body. The current `i` and `j` select the
rows when the statement reads `src` or writes `dst`.

A top-level loop can read a family declared earlier in the file, an
imported `codes` or `static codes` declaration, or a compiled
package header. It can bind the name or [the name and columns](#attach-attributes-to-named-codes).
Each row generates ordinary declarations. The incoming arithmetic mode
resumes after the loop.

Within a generated table or declaration family, a nested loop reads
its selector before binding new names. If the outer `n` is 3,
`static for {n} in ..{n}` gives `{n}` the values 0, 1 and 2 in its
body. Bare `n` still means 3. Code-family members keep their
spelling. A named static table supplies the same tokens to every client.
Write an inline list to use the enclosing bindings. In `[filled items]`,
an argument supplied for `items` occupies one
cell. It can be a path such as `u8.max`, a grouped expression such
as `(x +% 1)`, or a list such as `[2,3]` or `[]`.

You can import a generated code family or table even when a template
computes its name. A declaration can select its rows through direct or
transitive imports if the provider has no import path back to the consumer.
Mutually importing files share literal families during declaration expansion.
Their procedure bodies can also use the generated families.

The optional trailing `lookup read_color` defines `fn read_color name:bytes -> tag:word` with the family’s visibility. It compares the complete spelling, including case, and refuses on a miss. Small vocabularies use literal comparisons. For larger vocabularies the compiler estimates the dependent reads of a binary search inside each bucket. If testing one candidate saves reads within the same storage budget, the compiler first groups spellings by byte length. For multiple lengths it tries the first and final windows of each spelling, choosing a salt per length to place every member in a distinct slot. If this placement fails, it lets the first window move within the key, using an offset indexed by length. A second placement strategy selects the group from the length and middle window, then uses a one-byte selector to locate two windows. Both strategies verify the entire spelling before returning its tag. The compiler uses a sorted bucket search when placement fails. Only declarations requesting lookup generate the private tables and [search procedure](../std/code_lookup.vive). Each generated table must fit Core's 65,536-element limit.

With `c`, the package header exposes `VIVE_CODES_COLOR`. To keep a different symbol for existing callers, specify it after `c`. Its list of names and ordinals can supply both an enum and a string table.

```c
enum Color { VIVE_MEMBERS(COLOR) };
static const char *const colors[] = { VIVE_NAMES(COLOR) };
```

Pass the suffix of the generated macro name to these helpers.
`VIVE_MEMBERS(COLOR)` supplies each enumerator with its declared value.
`VIVE_NAMES(COLOR)` supplies its spelling as a C string in declaration
order. For a family with one column, `VIVE_VALUES(COLOR)` supplies the
value of that column for each row. Use `VIVE_CODES_COLOR(MEMBER)` with
your own callback to rename members or select several columns.

To project every C-visible family in a package header, define
`VIVE_CODE_TABLES(tables)` before including it. A header with C-visible
families calls this macro after defining their row macros. Each expansion of `tables(F)`
calls `F(name, rows, count, columns)` with the source family name, its
row macro, the number of members and the number of attribute columns.
The name comes from the declaration even when the package imports the
family under another name or uses an archived provider. Use `#name` for
the source spelling and `rows` to build a C identifier. For example,
``pub codes `io-result` c = Done`` supplies `io-result` and
`VIVE_CODES_IO_RESULT`. This callback collects all member spellings.

```c
#define SPELL(member, ...) #member,
#define LABELS(name, rows, count, columns) \
    static const char *const labels_##rows[count] = { rows(SPELL) };
#define VIVE_CODE_TABLES(tables) tables(LABELS)
#include "package.h"
#undef VIVE_CODE_TABLES
```

`labels_VIVE_CODES_COLOR` follows declaration order, including when a member has a
sparse ordinal. A callback can expand the list several times with
different row projections. Reserve `VIVE_CODE_TABLES` for the callback.
A row macro with that name disables the catalog.

The [catalog client](../tests/integration/packages/catalog-client.c)
compares the projected names, ordinals and floating-point values with
the results of compiled Vive calls. From the checkout root, run
`./dev check packages --match interop_codes.py` to build and run it
as both C and C++.

### Use source names in C++

The C header gives each public C product or open interface with an
unambiguous name a typedef. For example, `pub import sensor (Row as SensorRow)`
lets callers use `vv_obj_SensorRow`. For an interface `Reader`, use
`vv_table_vv_obj_Reader` for its callbacks. A product named `Reader_vtable`
keeps the name `vv_obj_Reader_vtable`. External C functions must leave
these typedefs available. If two modules publish different
records called `Row`, re-export them under distinct names.

A public type alias such as `pub type Reading = sensor.Row` also
names the same C type. The resolved target must take exactly the
alias parameters in order. For example,
`pub type Entry<K,V> = index.Item<K,V>` supplies an `Entry`
spelling for each exported application of `index.Item`. An alias
that fixes or swaps those arguments adds no C typedef.

Fixed arrays inherit their element’s public names, including through
nested arrays. The [catalog callback](../tests/integration/packages/header/client.c)
uses the C name of `Item[2]` to update a row. A generic product
keeps its canonical type arguments and also gets a typedef using their
public names, even for an argument unused in the stored fields. If an
argument has several names, the header prefers a
published declaration over a transparent alias and breaks ties alphabetically.

Public names work for opaque values too. A copyable `Payload` has a
`vv_snapshot_Payload` carrier. For a move-only `Image`, use
`vv_owned_Image` and `vv_borrow_Image(&image)`. A re-export gives the
same carrier and its loan operations the new spelling.

Define `VIVE_CPP_NAMES` before including the first package header. In
C++17 and later, `vive::types::Row` names the existing `vv_obj_Row`
record or interface. In C++20 with `VIVE_CPP_SPANS` it can also name
a `vv_val_Row` owner or snapshot. The alias keeps the original type,
layout and lifetime rules. It is independent of the member spelling.

With both flags in C++20, `vive::functions` has a class for each
package. Its members use the procedure names in the export table.
For example, if package `math` exports `scale = "vive_math_scale"`,
the host can use its procedure name in calls and template arguments.

```cpp
#define VIVE_CPP_NAMES
#define VIVE_CPP_SPANS
#include "package.h"

using math = vive::functions::math;
auto result = vive::borrowed::get_if<math::scale>(5);
```

`math::scale` refers to the typed worker selected in this translation
unit, including any inline entry. Taking its address gives the same
worker. An active macro with the same name suppresses the member
and stays defined. Both the package and procedure names must be portable
C++ identifiers. A dash in the package name excludes the whole class.
With split headers, include the chosen inline origin or the umbrella
before using a member. When passing a C array to a span parameter
through a function reference on GCC, use braces, e.g.
`calls::sample({bytes}, 1, &out)`.

For a family such as `codes Color c = Red Green Blue`, the same
header declares a scoped enum.

```cpp
#define VIVE_CPP_NAMES
#include "package.h"

using vive::codes::Color;
static_assert(static_cast<int>(Color::Green) == 1);
```

The enum has the declared ordinals and uses `int` if they all fit,
otherwise `uint64_t`. Replacing a hand-written enum changes C++ type
identity and can change symbol names. Keep the original declaration
where its identity or an explicit underlying type matters.

These spellings cover simple names already exposed by a package header.
A keyword, reserved spelling or active macro suppresses the type alias
or the entire enum containing that name. C names and code macros remain
available.

### Attach attributes to named codes

Adjacent columns can share a storage type in code families and numeric tables.
For example, `columns start finish:f64` declares two binary64 fields. Each
default value belongs to the column that names it.
Selecting `A_B as values` exposes a numeric column `A_B.x` as `values::x[i]`.
If you imported a module as `values`, `values.x[i]` reads its scalar
table `x`. The source contract uses `values::x` for the column and
`values.x` for the scalar. A different table `A` can declare a column `B_x` in the same module.
For a literal `Offsets::at[i]` in an imported fragment, a table or code
family visible there as `Offsets` must declare `at`. A caller’s private
`codes Offsets` cannot supply a missing column.
For a Reference client that reads `values::x[i]`, pack its provider with
`--body A_B.x`. For a named module such as `prices`, use
`--body prices.A_B.x`. The [catalog client](../tests/integration/packages/interop_codes.py)
replays a selected column after packing its body. If the spelling also
names a different worker, rename the table or worker before selecting
the body.

Use `columns` to attach typed values to each member. This table uses
the `Event` family above.

```vive
pub codes Action c VIVE_CODES_ACTION lookup action columns event:u8<Event> = Start cost:u16 label:bytes
  (Begin Open) 40 "begin stream"
  End event: Stop 12 "end stream"

pub fn event_for(name:bytes):word
  row := action(name)?
  return Action::event[row]

pub fn label_length(row:word):word
  text := Action::label[row]
  return text.len
```

`Action::label[row]` borrows the exact declared bytes, including any
embedded zero. A known row such as `Action::Open.label` or
`Action::label[1]` selects one literal without a runtime table read.
An index outside the table refuses. Use
`nameof(Action, row)` for the member name. Both `Begin` and `Open`
have the label `"begin stream"` with distinct row numbers 0 and 1.
`action("Open")` returns 1 and `event_for("Open")` returns 32.

A code used in a cell or a default, such as `Event::Start`, must
be visible where the family is declared. If it comes from another file,
import it there.

A numeric column such as `cost:u16` also accepts a built-in scalar
property. For example, `u16.max` supplies 65535, and `cost:u16=u16.max`
makes that value the default. The value must fit the unsigned column.

In a byte column, a bare identifier supplies its ASCII spelling.
A default of `..` uses each member’s own name. In `label:bytes=..`
it supplies the label string. In `kind:u8<Event>=..` it selects the
corresponding member of `Event`.
An override such as `label: done` gives the whole row the same label.
Use quotes for spaces, punctuation and escapes.
[See a lookup by label](../../surface/SYNTAX.md).

After the last required column, a positional row can stop or give
remaining overrides in declaration order as `name: value`. A row can also supply just the
required cells in order. To override a default in that form, put
`name: value` in that column’s position. Here `End` overrides `event`
before supplying `cost` and `label`. Each name in parentheses gets
the same cells and its own C macro entry, in the order written. All
member names must be distinct within the family.

The [framed source reader](../Vive/Compiler/Correspondence/Framed/CodeNames.lean)
checks the instructions and refusal paths for these reads, including the
search for a sparse tag. The reader and the compiler share the construction
of column literals and the packed pool. The check does not independently prove their encoding.

The same rows can generate a function for each member and select
the corresponding call for each count. For counts `[2, 3, 1]` the
total is `2 × 40 + 3 × 40 + 1 × 12 = 212`. The call refuses if
any count is missing or the arithmetic overflows.

```vive
static for (member, _, price, _) in Action
  fn cost_{member}(n:word):word => n * price

pub fn total_cost(counts:word[]):word
  amount := 0
  static for member in Action
    amount += cost_{member}(counts[Action::{member}])?
  return amount
```

A tuple binds the name and columns in order. Each `_` skips one binding.
`static for member in Action` still binds just the name. Unsigned
values bind as word literals, floating values as their IEEE bit words,
and byte values as quoted literals.
The same bindings work through an imported package header or in a
[derived table](#derive-a-lookup-from-several-code-families).

Column names in one tuple must be distinct after substitution. With
`syntax {T}`, a caller who supplies `Beta` can bind `(T, {T})` to
`T` and `Beta`. If both columns resolve to `T`, braces or backticks
alone cannot distinguish them. Rename one column, update its uses and
review the public fragment’s selected types and constants before
replacing its `template` pin. An inner loop can still shadow an outer name.

When `(T, {T})` binds `(Left, Right)` this way, forwarding `T` to a
helper supplies `Left`. Forwarding `{T}` supplies `Right`. If the helper
reads a type width or a byte lane, check the selected layout under
`referencedTypes` in the template.

A public argument can give a private column the name used by a later
helper call. Suppose `{name}` is passed to `syntax col`. Inside
`static for {col} in [pear]`, the call `expand Price(out, apple)`
supplies `pear` when the caller passes `apple`. If the helper has a
default such as `word(Book_{key}::Buy)`, look for the `Book_pear`
price in `constants` even if the public default selects `Book_apple`.
A quoted part contributes its letters to a longer catalog name.
Passing the literal `` `pear` `` to this helper also selects
`Book_pear::Buy`.
Suppose ``syntax {`col`}=pear`` has nested rows binding `col` to
`pear` and `{col}` to `lime`. Passing `` `col` `` selects
`Book_lime::Buy`. If the default instead reads `word({book}::Buy)`,
it selects `col::Buy`.

In a fragment body, `dst = word(Fee::left{(n+Rate::Base)}) +% word(Rate::Bonus)`
selects a fee using `Rate::Base`. Review that amount and each selectable
fee. `Rate::Bonus` stays private when the addition is its only use.
In a default, earlier inputs `syntax book=Rate, syntax key=ase` can
assemble `{book}::B{key}`. A call can also supply `(Rate::Base+0)` as
a whole operand. If the helper uses `{row}.tax` and receives
`Meter::Item`, the module that supplied `Meter` owns the lookup of
`Meter::Item.tax`. Review each selected value even when an edit
only swaps two already selected fees.

If `syntax key=slot{({rate}::Base+n)}` is used in `Fee::{key}`, the
supplier of `rate` still determines `Base` while `n` is open. Copying
the name does not also select a different module's catalog with the
same spelling.

A default such as `word(Price::Fee{(amount+1)})` can read a
different price when a caller overrides `amount`. Check the selected
prices in `constants`. With a default of `2` and an override of `3`,
they include `Price::Fee3` and `Price::Fee4`. This calculation
cannot select `Price::Fee` or `Price::Fee04`. Both stay private
unless another use selects them.

If `expand Write(dst,Amount::Tag)` supplies `n` in
`dst.Wire{(n+1)}[@0]`, check the call’s `constants` in
`expansions`. An earlier write might use `Wire2` and another
might use `Wire3`. Changing the tag from 1 to 2 still changes
which format writes last.
Suppose a column carries your `Offset::Tag` into the helper’s
`n+Offset::Tag`. In this call’s `constants`, `Offset::Tag` is
the helper’s value and `Offset=Offset::Tag` is yours.
A public `static amount=3` can also receive `4`. When a helper gets
`1` and `{amount}` as its two static inputs, review both reachable
prices even if the helper uses those inputs only in an omitted default.

Suppose a private caller supplies `` `Left` `` to `` syntax `col` ``,
binds `` {`col`} `` to `Right` and passes `` `col` `` to an imported helper as
`book`. In that helper’s default, `word({book}_Book::Buy)` reads
the caller’s `Left_Book::Buy`. `Rates::{book}[0]` reads the
helper’s `Rates::Left` column. Check the first value and the second
column’s type. The helper’s own `Left_Book` and the `Right`
column can change without replacing this pin. For `Price_{book}[0]`,
check the helper’s `Price_Left` table.

If a list supplies `(Left,Bid)` and `(Right,Ask)` to a default,
review those two pairs. Neither row asks for `Left::Ask`.

For `static {a}, static {b}={a}`, leaving out the second word
makes `F_{a}_{b}::Buy` read a name with two equal suffixes.
This holds at every visit through a list such as `[gate,0x1]`.
It also holds if `static for {pos} in [gate]` passes `{pos}` for `{a}`.
If a list supplies `[(1,0x1),(2,gate)]` and callers can replace
`gate`, review `F_1_1::Buy` and each available `F_2_{gate}::Buy`.
Changing `F_1_2::Buy` leaves this pin alone.

If the default computes `F_{(idx+{rate}::By)}::Buy` and you
pass `Step` as `rate`, check your `Step::By` as well as each
selected `Buy` in the helper’s file. An imported helper can
also read several of your catalogs through a single syntax input.
If two callers supply different catalogs both named `X`, the review
can list `{key}=X::N` and `{key}[1]=X::N`. The first comes from
the public fragment. The bracketed number counts calls back from
the reader, so `[1]` selects its immediate caller.

Before replacing a template pin, check the prices shown for
omissions and overrides. A helper can read prices from two
different catalogs at the same selector. For example, if the
public input defaults to `` `Left` ``, look for
`{book}_Book=Left_Book::Buy` even when the caller supplies a
second catalog for another part of the price.
When a marked column supplies `item` to `{key}::Fee`, check
`item::Fee` even if an inner column binds the bare name `item`
to `Other`.

Suppose you pass `apple` to `syntax col`. The fragment binds `col`
to `First` and then to `Second` in a nested row. Passing `apple`
to a helper selects `First`. Passing `{apple}` selects `Second`.
With two distinct inputs, passing `apple` to both does not merge
their selections. For `col` then `second`, a helper that takes either
`second` or literal `apple` reads `Second`. If the outer row instead
binds `{col}`, passing `{apple}` selects its `First` cell.
If you pass the unfilled `{apple}` to both `col` and `second`,
binding each in a separate row keeps both choices. Forwarding
`col` selects `First`, and forwarding `second` selects `Second`.
Before updating the pin, check the helper default against the catalog
selected by that spelling.

Two nested rows may bind `` `col` `` and ``{`col`}``. Under
``syntax `col`=First``, these rows can give an operand `{col}` different
catalogs depending on the caller's spelling. For example, let the
outer row select `First` and the inner row select `Second`. A helper
taking `{col}` reads `First` by default and reads `Second` if the
caller supplies `{col}`. If the helper defaults to `word({book}::Buy)`,
review `Buy` from both catalogs before replacing the template pin.
Swapping the two column spellings keeps the marked selection on the inner row.

With `syntax col=First`, suppose separate rows bind `{col}` to
`Left` and ``{`col`}`` to `Right`. A helper receiving `col` or
the same input through `..` reads `First` by default. Passing
``{`col`}`` to the public input instead lets the inner row
supply `Right`. If the helper reads a byte layout, review both
`First` and `Right` before replacing the pin.

A caller's column can also supply a catalog member through a private
fragment. For example, ``static for `T` in [member]`` can pass that
column to `syntax T`. In a later tuple ``(T, `T`)``, forwarding
`T` or `{T}` reads the first column. If it supplies a byte layout,
check that layout in `referencedTypes`. To keep the original member,
pass `member` separately to an input that neither column binds.
If `member` is a public input, forwarding it to a helper with
default `word(Fees::{key})` can read any entry in `Fees`.
Inspect those prices in `constants` even when `member` has a default.

A statement can compute a label from a static input. With `stem=low`
and `amount=7`, `word(Fee::{stem}{(amount / 2)})` reads `Fee::low3`.
For a closed call, inspect that member in the helper's `constants`.
If the caller supplies `Tag::Rate` for `amount`, check `Tag::Rate` in the
static input's `constants` too. A rate of 6 selects the same label
but can change the result when the statement also reads `amount`.
The same review follows `static rate := Tag::Rate` before the call
and `static price := amount / 2` inside the helper. For example,
`Fee::stem{price}` uses the literal prefix `stem` and selects
`Fee::stem3`. To use the input `low` instead, write
`Fee::{stem}{price}`. An unused public syntax parameter leaves
this selection closed. The review follows continued lines, quoted
words and required static inputs forwarded by `..`.
If the helper declares `syntax amount`, it can receive `Tag::Rate`,
an earlier word or an expression such as `(rate + 0)`. If the
helper reads `amount`, look for the caller’s code value in the review.
A loop can supply the word too, as in `static for k in [Tag::Rate]`
followed by ``expand Charge(dst,low,`k`)``. Each `..` forwards a
matching word to a required syntax input. For `syntax amount=5`,
it leaves the helper’s default in place.

If a helper takes `syntax prices`, pass a list such as
`[(Tag::A,Tag::Idle),(Tag::B,Tag::Idle)]`. A loop
`static for (rate,spare) in prices` that reads only `word(rate)`
selects `Tag::A` and `Tag::B` from the file that wrote the list.
Look in this expansion’s input for their `constants` and ordered
`rows`. The unused cell appears as `_` in each row. Changing
`Tag::Idle` leaves the approval intact. Reversing or repeating
the selected rows requires a new approval.

A helper can select the catalog itself. For `stem=low`, the review
includes `F_low::N` if the helper assigns `static price := F_{stem}::N`
and reads `word(price)`. If the helper declares `` syntax `stem` ``,
the selection can also appear in a catalog or member name, such as
`` F_`stem`::N `` or `` Fee::pre_`stem` ``.

Look for codes used in the arithmetic too. For example,
`Fee::low{((Tag::Rate + i) % 2)}` with `i` in `[0,1]` selects both
`low0` and `low1`. Changing an even rate to an odd one reverses
their order, so the review includes `Tag::Rate` as well.

With `static for key in [Left,Right]` and a nested
`static for cell in [key]`, an offset such as
`word({cell}_Pos::{member})` can read from both `Left_Pos` and
`Right_Pos`. If callers choose `member`, review their selectable
offsets in `constants` before updating a saved contract. The same
rule applies when the catalog name goes to a helper.

A caller can also choose the outer column's name. Suppose
`syntax key=First` names a column with value `Left`, and an
inner loop reads `item in [Right]`. Passing `Right` for `key`
makes the list read `Left` from that column. Passing the literal
`` `Right` `` keeps `[Right]` unchanged. Review both catalogs
when the inner loop reads `{item}_Fee::{member}`.
For `` syntax `key` ``, nested `` `key` `` and `` {`key`} ``
columns can expose the inner cell when the caller passes a hole.
If that cell contains `Right` and the body reads `{key}_Fee::{member}`,
review the private members of `Right_Fee` too.

Suppose three nested columns all declare `` {`key`} `` over
`[A]`, `[B]` and `[C]`. If the fragment also takes
`` syntax {`key`} `` and reads `{key}_Fee::{label}`,
passing `` `key` `` selects `A_Fee`. Passing `key` selects
`C_Fee`. Review both catalogs in `constants`. Editing only
`B_Fee` leaves this approval unchanged.

A braced input such as `syntax {key}` keeps the bare column
`static for key in [Right]` private. In that scope, a single fee
expression can read both `` `key`::{member} `` and
`` `key`_Fee::{member} ``. The first reads the catalog named
`key`. The second reads `Right_Fee`. Review both catalogs in
`constants` before renewing the approval.

The same choices survive a call to a helper that takes
`` `key` `` and `{member}` separately. Look in the helper’s
`constants` inside `expansions`.

If a caller names the columns of a fixed row `(A,B)`, read the
catalog and member together. Passing `Book,Item` to the header of
`Rate_{Book}::{Item}` selects `Rate_A::B`. Reversing the names
selects `Rate_B::A`. Check for `Rate_A::A` too if the caller can
supply the row `(A,A)`.

A forwarding range can carry a static input without naming it.
For example, `pub fragment Quote(place dst,static k=1)` can call
`expand Next(..)`. If a later helper uses `k` to select a catalog
member, inspect its `constants` for both the default and choices
such as `Frame2::Width` reached by `expand Quote(dst,2)`.

A public argument can name a column in the fragment itself.
Given `syntax T=i`, `static for {U} in [i,j]` and
`word({T}_Fee::At)`, passing `{U}` selects the fragment’s
`i_Fee::At` and `j_Fee::At`. Inspect both in `constants`.
A public wrapper can forward this choice under another name.
If `Relay(place dst,syntax key=i)` calls `expand Read(dst,{key})`,
inspect the same two fees when callers pass `{U}` to `Relay`.
The wrapper can have its own `j_Fee` with the same price.
Edit the catalog in the module that declares `Read` to change
the amount selected by its local column.
An enclosing caller column can also supply a suffix through a
protected argument, as in `` expand Read(dst,`T`) `` inside
`` static for {`T`} in [k] ``. Check `Fee_k::At` when the
statement reads `Fee_{T}::At`. The same selection can feed a
static initializer, condition or range bound. For example,
`static if {T}_Fee::At < 4` reviews the selected price even
though the caller receives only the chosen arm.

Parentheses around a condition do not change its catalog lookup.
Inside `` static for `T` in [i,j] ``, check both `F_i::N` and `F_j::N`
when the condition begins `` static if F_`T`::N < 14 ``.

A fixed local can rule out a row. If `static live := (0 == 1)`
guards the only read of `Fee_{T}::At` in `static if live`, that
fee stays off the approval. With a public `static flag=0` and
`static live := ({flag} == 1)`, the caller can pass `1` to
enable the read even inside `` static for `flag` in [0] ``.
Parenthesized initializers can span lines in both cases.

Suppose a helper takes `static flag` and `syntax pairs`. Its
`static for (flag,T) in pairs` binds the flag tested by
`static if {flag} == 1`. Even if the public fragment passes `0`
for the helper's flag, you can supply `[(1,Blue)]` to reach
`Book_{T}::At`. Review includes `Book_Blue::At`. An independent
quoted column in your call can also supply `` {`flag`} `` inside
a private loop over bare `flag`. With both `` `flag` `` and
`` {`flag`} `` bound privately, the marked column supplies `{flag}`.

If the public fragment supplies `[(0,{key})]` instead, changing
`key` leaves the first cell at zero. A guarded fee reachable only
with flag `1` stays off the approval.

The name of a column can select a different arm. Suppose
`Read(place dst,syntax T=Green,static flag=0,syntax pivot=flag)`
nests `static for pivot in [1]` inside
`` static for {`flag`} in [0] ``. It sets
`` static live := {`flag`} == 1 ``. Calling
`` Read(dst,Blue,1,{`flag`}) `` names the inner column with the
outer spelling. The inner `1` enables `static if live`, so a
`Book_{T}::At` read there includes `Book_Blue::At` in review.
The same applies to the `static else` arm of `static if live == false`.
An earlier assignment can supply the inner value too. With
`syntax flag=0`, a loop over `` `flag` in [0] `` followed by
`static flag := 1` and `` static live := {`flag`} == 1 `` can
select the fee when the caller supplies `` `flag` `` inside
`` static for {`flag`} in [1] ``. Review follows those bindings
in source order through the assignment, test and member read.
If `expand Inner(dst,{S},{P})` forwards `P` into `syntax flag`,
that same caller can supply the `1` for `static live := flag == 1`
inside `static for flag in [0]`. Review follows the forwarded
operand even when the inner column has the parameter's spelling.
If you assign `static yes := live && !peer`, review must allow
an independent caller input to change `peer`. With
`static yes := live != live`, `static if yes` stays inactive.

A `syntax` argument can supply operators. For example, passing
`false||1` for `syntax flag=0` in
`static yes := false && flag == 1` enables `static if yes`.
The expanded test is `false && false || 1 == 1`. To keep the
comparison inside the right operand, write `false && (flag == 1)`.
A `static flag` is already one value. If you use `syntax flag`
to compute both `static first := flag == 1` and
`static second := flag == 0`, the argument `true||0` makes both true.
Later uses of `first` all use the same Boolean value. Renaming this
private word and its uses to a fresh name leaves the price unchanged.
If you forward the input with `expand Take(dst,{T},{flag})`, grouping
the comparison in `Take` keeps the same arm inactive.
Two tests can read different values of the same word. Given
`static flag=0`, save `static first := flag == 1`, then bind
`static flag := 0` and `static second := flag == 0`. When the caller
supplies `1`, both tests are true. Review includes a fee selected
under `static if first && second`. Each test reads the binding in
scope at its own line, including through a quoted private word.
Suppose you set `` static `n` := 0 `` and then `static n := flag`.
The guard `static if {n} == 1` can select the fee when the buyer
supplies `1`. If the two local words are `` `n` `` and `` {`n`} ``,
`{n}` reads the braced binding in either order.
With the formal `` static `flag`=0 ``, the assignment `static {flag} := 0`
changes a later read of `` {`flag`} `` too. With `static {flag}=0`,
the hole itself is the formal. A private `static flag := 0` leaves
the buyer’s input available through `{flag}`.
An unrelated declaration such as `type Amount = word` leaves these
choices unchanged. If you rebind a static input to another input
with `static flag := other`, review includes the price when the
buyer can select the arm with different values for the two inputs.
For example, after `static first := !first`, a following
`static second := !first` reads the new Boolean. The test
`first != second` now selects its arm.

Syntax can also supply the name of a static local. In
`` Read(place dst,syntax T=j,syntax `flag`=0) ``, consider
`static {flag} := 0` followed by `static live := {flag} == One::N`.
A caller inside `` static for `flag` in [1] `` can pass
`Read(dst,j,{flag})`. When `One::N` is `1`, the caller’s
column enables `static if live`. Review the members that arm
selects. A wrapper can forward the name. Passing a fixed name
for an ordinary local whose value remains `0` leaves the arm off.
Repeating a private Boolean word uses the same value each time.
Neither `static if live && !live` nor `static if live != live` can select the fee.
Keep it private even if the caller can change `live`. With
`static if true && live` the caller can still select the fee.

A caller and an imported helper can each own a catalog named
`First_Pos`. Suppose you pass `First` to the helper’s
`` syntax `key` ``. It binds a bare column `key` over `[Left]`
and then a quoted column over `[First_Pos]`. With an open member
`Last`, the helper can read its own offset as `` `key`::Last ``
and yours as `` `key`_Pos::Last ``. Inspect both values under
`First_Pos::Last` and `` `key`_Pos=First_Pos::Last `` before saving the
new template approval.

With a bare input `syntax key`, the two private columns
`` `key` `` and `` {`key`} `` can each supply a fee.
The whole catalog uses the quoted column. The component
in `` `key`_Fee `` uses the braced column, even when the
two headers occur in reverse order.

Use `lookup action by label` to search a `bytes` column. Each key must
be nonempty and distinct after decoding escapes. This example uses
member names for lookup because the first two labels are identical.
Lookup compares every byte, including embedded zeros, and refuses on a miss.

With columns, row numbers are dense. Here row 2 has wire code 255.
The type `u8<Event>` accepts members of the visible `Event` family,
including an imported family. To use numbers or qualified names such
as `Event::Start`, declare the column as `event:u8`. Either spelling checks the value against
its declared width and exports the same number. Each unsigned column
(`u8`, `u16`, `u32`, `u64` or `word`) becomes an indexed table.
Read a numeric or byte column with `Family::column[i]`. This selects
the declared column even beside a local `Family`. Use `Family.column[i]`
for an indexed field of that local. `A_B::cost[i]`, `A::B_cost[i]`
and `A_B_cost[i]` can read three distinct declarations. An out-of-range
index refuses. A code family and a numeric table in one file may share
a name if their column labels are distinct. Mark either or both `pub`.
Private numeric workers cannot serve as host entries.
Both `word` and `u64` store all 64 bits.

Declare a floating column as `f32` or `f64`. Write a decimal such
as `16`, `-0.0` or `2e-3`. Each value rounds once at its
declared precision, including subnormals and overflow to signed infinity.
Indexing returns a floating value of that precision. The package keeps
its exact bits and exposes a numeric constant in the C99 or C++17 macro.

For data addressed by its row number, a numeric `table` can group related
columns. Indent the schema and data rows under the header. A dedent
or end of file closes the table. The first data row has index zero.
The following table declares
two columns with two entries each. `Price::unit[i]`
returns an `f32` rounded at the declared precision, and `Price::group[i]`
returns the unsigned group as a word. Both lookups refuse for `i >= 2`.

<!-- vive:check -->
```vive
pub table Price
  columns unit:f32 group:u16
  -0.0 33
  1.25 65535
```

A single floating table can place several values on each line. For example,
`adjustment[1]` returns the `f64` value `0.25`. The unmarked table is local to the file.

<!-- vive:check -->
```vive
table adjustment f64
  -0.0 0.25
```

Use `pub table` to expose the values and any offset table to importers.
Suppose `book` declares `pub table cells u16 offsets starts u8`.
After `import book (cells as values)`, a loop over `values.rows[k]` uses
the endpoints in `book.starts` even if the caller defines its own `starts`.
An imported fragment can use a private table from its defining file.
To let the caller supply a table name, declare a `syntax` parameter.
The [compiled package example](../tests/integration/packages/native_tables.py)
pairs the caller’s selected row with private weights. It links the table
workers without publishing their bodies.

The C macro supplies the name, row number and all attributes. A
`bytes` column is a C string literal, including any embedded zero bytes.
Only a selected lookup key contributes bytes to the search tables.
A C or C++ caller can build a table indexed by row number.

```c
#define LABEL(name, row, event, cost, text) text,
static const char *const labels[] = { VIVE_CODES_ACTION(LABEL) };
#undef LABEL
```

### Derive a lookup from several code families

Use `static codes` with `member=value` to copy the assigned integers from an
existing family. Here a typed `u8<OptionalKind>` column can use `Absent`,
while the `Kind` C header exposes just `Read` and `Write`.

<!-- vive:check -->
```vive
pub codes Kind c = Read=8 Write=42
static codes OptionalKind
  static for member value in Kind
    member=value
  Absent=255
```

The copied values use ordinary code rules. If a new member of `Kind` takes
the value 255, the compiler reports the duplicate in `OptionalKind`.

To combine visible code families, write `static codes` and
specify the columns you want to keep. A long schema can place its fields
indented below a bare `columns` header. This example sorts names across two
groups while retaining the original group and wire values.

<!-- vive:check -->
```vive
codes Kinds = Warm=4 Cool=9
codes HueWarm = Red=12
codes HueCool = Blue=64 Green
pub static codes Hue c VIVE_CODES_HUE lookup hue columns group:u8<Kinds> wire:u16
  order by name
  static for kind in Kinds
    static for member in Hue{kind}
      member kind Hue{kind}::{member}
```

Here `hue("Blue")?` returns 0. `Hue::Blue.group` is 9 and
`Hue::Blue.wire` is 64. Use `Hue::wire[i]` when you have a computed index.
Without `order by name`, the first row is `Red`. A group such as
`(alias_{member} member)` creates two rows with the same cells. Sorting
places each name independently. Duplicates are errors in either order.
You can also write `expand Member slot_{i}` inside a loop that binds
`i`. All rows supplied by a fragment participate in sorting and lookup.
Later projections and importers see the same rows. [Imported table example](../tests/integration/source_forms/logical_calls/families.py)

A fragment invoked in a static catalog can take an indented block. The
catalog substitutes the enclosing loop's names in the block before
splicing it into the fragment. For example, `TextRows` in
`std.catalog_rows` accepts a list of names and byte strings.

<!-- vive:check -->
```vive
import std.catalog_rows (TextRows)

static codes Problem columns message:bytes
  expand TextRows "Could not allocate " " object!"
    array "array",
    stream "stream"
```

The value of `Problem::array.message` is `"Could not allocate array object!"`.
The suffix defaults to `""`. For example, `expand TextRows "Missing "`
adds only a prefix.
The same module provides [`Cases`](../../surface/SYNTAX.md#share-rows-in-static-loops)
to execute a block for each matching row inside a procedure.

Adding a name can shift the indexes of all names that sort after it.
Use the original group and wire value when an external identifier must
stay stable.

## Build two clients of one library

The [application manifest](../tests/integration/packages/application/vive.toml) exports both the guarded and direct clients of `wire`. Build the archive and header together.

```sh
readers=core/tests/integration/packages/application
products=$(mktemp -d)
./vive package build "$readers" --kind static -o "$products/libreaders.a" --header "$products/readers.h"
cat "$products/readers.h"
```

The header declares `vive_guarded_read` and `vive_direct_read` with the types of their checked wrappers. Include it in the C client and link the archive. `--header` works for static and shared libraries and can recover declarations from a cached build. See the [C client test](../tests/integration/packages/native_linking.py) and [native ABI guide](../tools/native.md).

Exports share identical type declarations, including the storage layouts
and C++ aliases of opaque values. If two headers give
the same interface incompatible method signatures, the C or C++
compiler diagnoses the conflict even when the entry names match.
Include headers from the same package build.

Choose `--kind shared` for a dynamic library. On macOS the install name defaults to `@rpath/<output filename>`. A client linked with `-Wl,-rpath,@loader_path` can move with the library beside it. Override the install name at build time with `--ldflag=-Wl,-install_name,NAME`.

To compile the C in your host build, run
`./vive package emit "$readers" -o "$products/c"`. Include the generated
`package.h`, add `core/runtime` to the include path and supply the
foreign providers. The report lists the current C files in `units`,
required runtime files in `runtime` and input dependencies in `sources`.
For a relocatable CMake source bundle, see [Python staging](../../python/README.md).

Vive traces calls from the exports and groups workers that share a
disposer. Each reachable worker needs a checked body. An unselected
specialization may depend on a prebuilt worker. If an export needs
that worker, `emit` reports its archive and, when available, its source
declaration. For a public root such as `supplier@1/lib.vive#outside`,
repack the supplier with `--body outside` and rerun `emit`.
Use `package build` to link the prebuilt object directly.

On repeated runs, `emit` keeps unchanged files and removes obsolete
units and headers marked as generated. Older, unmarked units may
remain. Compile the files listed in `units`.

If a compiler worker reports a Lean panic, the package command fails
without caching the worker's result. Include the first panic message
and the package command when reporting the compiler bug.

### Use the caller’s floating-point rounding mode

If a C caller sets the rounding mode for an addition, call
`ambient_f32_add` from the package and grant its declaring module in
`vive.toml`. The [rounding example](../tests/integration/packages/ambient/vive.toml)
imports the operation and grants it separately.

```toml
[dependencies]
std = { modules = ["ambient_f32"] }

[native]
trust = ["std@1/ambient_f32.vive"]
```

The [package](../tests/integration/packages/ambient/client.vive) includes two callers
of the imported operation. `vive_sum` uses the caller’s rounding mode for the addition.
`vive_double_sum` then doubles the sum with a checked `fp.add`, so its
wrapper requires the checked floating-point environment at entry. The
grant authorizes the ambient addition in both procedures.

A file can select native floating operators in its own logical bodies
with `arithmetic checked ambient` or `arithmetic wrapping ambient`.
In the example, the imported `Sum` family uses its defining policy
when instantiated in `client.vive`. Its addition needs the grant for
`rounding@1/client.vive`, where the generated leaf resides. The `[checked]`
pin on `twice` selects ordinary floating addition within that procedure.

Run `vive package interface PROJECT` to see which public procedures require
default floating-point controls. The `requires_default_fp` list uses the
published procedure names, including aliases and module qualifiers. It
includes requirements inherited through calls. In this example it contains
`double_sum`. The report uses the checked package interface before native
specialization, so a generic procedure’s requirements can depend on its
eventual bindings. This command does not compile C.

To find the cause, run `vive package inspect PROJECT --entry double_sum`.
The `default_fp_path` array follows a shortest call chain in the selected
graph. It gives the source location at each call and ends at the first
strict operation in that procedure or the compiled dependency that requires
it. Here the path reaches `fp.add` in `twice`. An empty path means the
selected entry needs no default controls from its caller.

[WithDefaultFP](../std/native-services.md) supplies the environment
inside a scope. A custom driver may declare `noescape default_fp` only
if it installs default controls before each callback and restores the
caller's environment on return. The shortest path excludes these
callback edges. Strict arithmetic elsewhere still requires entry
preflight. A scope does not waive any other provider or storage grant.

The callback after `via` uses the driver's lexical imports. For
`import "policy.vive" (Worker as Action)`, write `via Action.apply<W>`
to select the defining worker with the driver's type argument `W`.
When `via use(weights)` captures a byte view, the callback must
preserve its descriptor. If an imported worker stops guaranteeing
that preservation, `vive package check` rechecks the callback even
when the worker's signature stays the same.

Use `WithSavedFP` or a trusted `noescape saved_fp` driver when a
callback should start with the current controls and retain accrued
exception flags. The driver restores the caller’s controls on return.
A saved scope keeps the callback’s entry requirement for arithmetic.

An entry can use the same helper inside and after a scope. While a
strict callback is active, the helper restores the controls after its
host calls. When the driver returns, an ordinary caller resumes in its
own mode. If a later host call changes that mode, the following call
sees the change. Inside a nested scope with no deterministic arithmetic,
successive host calls can likewise observe each other’s changes until the
nested driver restores its caller’s environment. See the [scoped example](../tests/integration/packages/native_services/client.vive).

Two entries can share an integer helper that makes several host calls.
When the entry requires default controls, Vive restores those controls
after each synchronous host call, including one that refuses. This applies
when the helper is local, compiled separately or loaded from a package
archive. An integer-only entry can still use the same helper under another
rounding mode and observe changes made by the host. See the
[two-call example](../tests/integration/packages/linked-controls.c).

A linked worker reports two independent facts. It can require default
controls, and a call or disposer it reaches can change those controls.
Changing either fact in an imported worker makes `vive package check`
recheck its callers. For example, an [ambient callback](../tests/integration/packages/native_providers.py)
can no longer call a worker that starts releasing storage marked
`clobbers_fp` or starts doing arithmetic that needs default controls.
The same check applies if the worker starts a parallel region, even if
its header already required `spawn`.

When a worker only has the second property, a strict caller selects a
protected version at link time. The versions share the same frame and
calculations that cannot reach a host call or assembly. Changing a
caller can add or remove a protected worker without rechecking the
helper. A package archive supplies both versions for future clients.
Repack older archives from source before linking them.

Build the library and run its [C caller](../tests/integration/packages/ambient/client.c).

<!-- vive:run -->
```sh
example=core/tests/integration/packages/ambient
work=$(mktemp -d)
./vive package build "$example" --cache "$work/cache" --kind static \
  --header "$work/rounding.h" -o "$work/rounding.a"
cc -I"$work" "$example/client.c" "$work/rounding.a" -lm -o "$work/client"
"$work/client"
```

The client sets `FE_TOWARDZERO` and calls `vive_sum` to add 1 and
three quarters of the gap between 1 and the next binary32 value.
The call succeeds and writes the encoding of 1 (`0x3f800000`). In the
same mode, `vive_double_sum` returns `false` and leaves the previous
result in the output slot because its checked operation requires rounding
to nearest. The client checks that its rounding mode survives both calls.
On x86-64 it also exercises flush-to-zero. A passing client exits with status 0.

#### Flush subnormal operands in a separately rounded product and sum

`f32_bits_flush(bits)` replaces a binary32 subnormal with the zero
of the same sign. `f32_bits_mul_then_add_flush(prior, left, right)`
rounds the product and the subsequent addition in the caller’s rounding
mode. It flushes each operand, the product and the sum, and returns the
canonical NaN bits for a NaN result. The inputs are binary32 encodings
held in words. [Bit operations](../std/ieee_bits.vive) and [scalar arithmetic](../std/flushed_f32.vive)

For a row, instantiate `FlushedProductRows(name, Kernel)`. Like the
ambient scalar operations, this driver runs synchronously under the
calling thread's controls and is unavailable in a parallel worker. Call
`name(dst, x, y)?` with a writable byte view and two readable views. The
kernel fragment receives the borrowed views and an
update operation. It uses the supplied update for its floating-point
arithmetic and chooses the layout and iteration order. Declare the views
as `place` parameters and the operation as `syntax update`. The package
above includes the required grants and maps the typed driver to
`ieee_inputs.h`. [Row example](../tests/integration/packages/ambient/client.vive)
and [package configuration](../tests/integration/packages/ambient/vive.toml)

For sums, `f32_add_flushed_inputs(x, y)` replaces subnormal operands
with signed zeros before rounding the addition in the caller’s mode.
An exact subnormal result can survive when the caller selects gradual
underflow. The product helper flushes the separately rounded product
and sum. Instantiate `FlushedAddRows(name, Kernel, Shape)` for one source
view and call `name(dst, src)?`.
The kernel receives its shape, an editable destination, the source and
the typed addition. It determines leaf order, grouping and stores.
[Pair sums](../tests/integration/packages/ambient/client.vive)

On x86-64 the driver can lend denormals-are-zero to its synchronous
worker when the mode is supported and traps are masked. It restores
the caller’s controls while retaining accrued flags. Other calls use
the software update from the start. If an entered worker refuses after
a write, the operation returns that refusal and the written prefix.
[Row capability](../std/native/flushed_f32.vive)

### Compile a host export with its callees

Use `local` when calls between generated C files dominate an export's cost.

```toml
[exports]
scale = "vive_scale"

[native]
local = ["vive_scale"]
```

The default planner can import a small helper called in a loop. A primitive
ambient operation counts as one expression even when the loop planner has
no vector form for it. In this [example](../tests/integration/packages/ambient/client.vive),
`sum_samples` can include `sample` and still use the caller's rounding mode.
A direct C call also counts as one expression. If the provider supplies a
header, the C compiler can inline its definition in the worker.
Use `separate` to keep other workers from importing the body.
For a byte-view reader, callers outside that boundary can reuse their
plans after a body edit. A change to its signature or refusal behavior
still reaches those callers. File-level separation allows imports within
the file.

Two procedures in one source module can share a checked helper for
the same floating-point operation or indexed edit. For example,
`advance(edit rows[i].left.total, amount)?` can use the same helper
at different indices. Editing `right.total` selects a different path.
Each call still checks its index and follows its own refusal edge.
The compiler also keeps the shared editor when some calls use literal
indices and others use variables. Its checked worker can lend the selected
row directly, avoiding a copy of the other fields.
The [two-counter example](../tests/integration/source_forms/live_fields.vive)
uses both paths. The native planner can import a shared helper into
each hot caller.

A call such as `convert(1, x)?` may need just one branch of a
shared worker. A word operation on two literals, such as `16 >> 3`,
also supplies a known input on its successful exit. After planning
loops, Vive [groups calls](../Vive/Core/Optimize/ContextCalls/Groups.lean)
by their known inputs. If each group takes one forward success path,
preserves its inputs and returns one fresh scalar, the
[import planner](../Vive/Core/Optimize/ContextCalls/Price.lean)
counts the remaining word operations and guards. A guard may branch
directly to refusal. A group reduced to copies or literals costs one
step. All groups together must fit the unit’s budget.

For instance, `bits_spread_lanes(x 5)?` can become part of a loop
over packed words even when another caller supplies a variable width.
Folded guards can leave chains of forward jumps. Each step of the
loop planner pays for an operation and at most one extra forward
jump. This bounds the work even when a helper has a cycle.

For each group, every caller after the first might duplicate the
remaining operations. Their total across groups must fit the size of
the original worker. Several calls in one body count as one caller,
and a constant result adds no operations. If these conditions fail,
the planner can still import the worker when every group reduces it
to fewer instructions with no calls and their sum fits the budget.

A final host link counts calls and published entries across the whole graph.
When a worker has one use with a fixed input, its reachable instructions
provide the allowance for the literal specialization. In the caller's
unit, the reduced worker can bring private implementations from its
source file. A separate implementation with a single use can move with
that group. Shared workers in the file cost their ordinary import price.
The planner pays for those copies from the original unit's budget,
including its private helpers. Cold workers and explicitly separated
definitions keep their boundaries. For placement, the link records
the first two calls to each worker in a body. They distinguish an
absent, unique or repeated use. Adding a third call to the same
worker can reuse placement for unrelated units. The planner still
rechecks the edited body and propagates changes in its cost and effects.

Editing the worker can change the decision even when its size and signature stay
the same. Callers with a dynamic selector can still use the
shared worker.

A worker returning one fresh scalar from scalar inputs or borrowed objects
can answer several queries with different known inputs. For instance, a unit
can test separate literal bits of a borrowed mask. If every call supplies
a known word and each distinct tuple belongs to one calling procedure,
the planner tries to bring the worker and its callees into the unit.
It charges the ordinary cost of each new body
against the allowance left after other imports. The native compiler can then
fold the bit positions into loads and masks.

If a unit has its own copy of a public worker, Vive compares the callers
one argument at a time. For example, two callers may request the same
operation on different word widths. The local worker can drop the other
operations and keep the width as an input. An unknown value rules out
specialization at that position. An opaque call rules it out altogether.

Vive estimates how much work the known arguments remove from a local
copy. If the remaining path makes no calls, any reduction suffices.
If calls remain, Vive specializes only when the estimated saving covers
the cost of the remaining body. Small changes in a large worker can
otherwise prevent the native compiler from inlining hot calls. This
rule estimates cost from reachable instructions. It cannot predict
every native inlining decision.

A later worker can inherit inputs that agree at every call to its
caller, even if rewriting the caller would save nothing. For example,
`relay(1, 8)?` and `relay(1, 16)?` agree only on the first input. If
`relay` passes both inputs to `pick` unchanged, `pick` can specialize
the first one. Public entry points and opaque calls supply no such facts.

If the shared inputs save too little work and the calls supply different
tuples, the [planner](../Vive/Core/Optimize/ContextCalls.lean) groups the
calls by their full set of known arguments. For example, two callers may
convert rows of the same width to different formats. The width alone
may eliminate no work, but fixing the format selects one conversion.

A third caller could pass the same width and choose the format at
runtime. That caller keeps the general worker. Vive can still specialize
the first two calls if each format gives a smaller body containing no
calls. Each added body can then participate in loop optimization.

The widths can vary too. For four widths and eight formats, trying every
combination requires 32 analyses. Vive first asks whether it can afford
to try all the combinations, whether each saves work and whether the
resulting bodies together fit in the original code budget.

If any of those tests fail, Vive tries fewer combinations. It keeps
the shared inputs and the inputs the worker compares with literals.
If only the format controls a branch, this gives one trial per format.
Each resulting worker still takes the width as an input. Calls with only
the shared inputs use the general worker. Each additional worker must
be a leaf. Both attempts draw on the same analysis budget, including
the trials that failed.

[Check coverage](checked-declarations.md#check-proof-coverage) for the
entry you ship. Specializing a helper can enable a packed floating-point
loop. The C reader can verify the scalar calls in this
[example](../../proofs/lean/checks/ViewC.lean), but does not yet verify
the grouped floating-point updates from two views in the speed profile.

The exported worker
accepts the full input domain. Native providers, callbacks and resident
editors keep their own inputs and trust requirements.

When many cases pass the same values to different linked workers, the
[emitter](../Vive/Core/Native/LinkedChoice.lean) can select a function
pointer and prepare the arguments once. It uses a table when at least
half the indices have an entry. Gaps follow the original default case.
It keeps the original branches if a call needs a new loan, forwards
a captured frame, carries protocol state or can fault. A specialized call
or a caller with local slots also retains its original path. Debug builds
preserve the source steps.

The planner can put a small integer helper in the caller's C file
even outside a loop. For example, a guard can refuse an invalid
span, or a helper can return both its endpoints. A helper that can
refuse must preserve all its inputs on both outcomes and publish
any fresh results only on success. A guard needs no other result.

The planner prices the longest forward path once, counting each
calculation or comparison. A scalar field of a record argument can
supply an operand, as in `span.first + (span.count - 1) * span.step`.
Reading a field, placing a word literal or returning a register adds
no calculation. This lets a predicate such as `kind in [2 5 9]` share
its definition with callers while charging each comparison.
A checked cast or simple integer calculation costs one operation
and one branch. For example, a helper returning `n + 1` for a
`u16` can share a unit with each caller. At 65,535 the addition
refuses, so the planner follows both outcomes and keeps the check.
The same native rule accepts `divmod q r n d ?` when both destination
slots are fresh. The planner charges one division and, if the divisor
may be zero, one branch. A caller can use the quotient, the remainder
or both directly. [Placement and refusal examples](../tests/integration/packages/plan_values.py)
The estimate allows for a call and return. An indirect call passes
each word or record input through an addressable slot. Count one store
for each, and an address, store and read per additional result.
On paths that return a fresh value, the caller can also eliminate
the first result store. A path to refusal has no such saving.
A function with many short branches
can still be large. The planner counts each reachable calculation and
comparison once across the whole body. For this estimate it adds
one read per input and a store for the first result to the same call
cost. The native compiler decides whether to inline. Editing a helper
can rebuild callers that imported it.
Use `separate` to preserve an external call to a shared worker.

For an `inline = true` export, both the header and the addressable
function can use the same checked definitions. This works when the
entry is the worker’s only caller, all its places hold plain values
or loans, and every callee is a small scalar helper of the kind above.
An archive or another unit that uses the worker still gets
a linkable symbol. If a callee changes or matches `native.separate`,
Vive reconsiders placement even if the entry itself is unchanged.

When a comparison or narrow store uses a fresh result, Vive can also
substitute the expression in the caller's checked instructions. This
step requires that every path succeed and preserve the inputs. The
compiler follows the result through copies, even when both call exits
lead to the same block.

For example, a small predicate can take `bytes` and return whether
the length is four. A caller can use it with `mutbytes`. When the
only use of the result is a comparison with a constant, the caller
can branch directly on the length. The bounds analysis can then use
that condition on the selected path. [Example](../tests/integration/checked_optimizer/accesses.vive)

A helper can also mask or replace certain encodings from a 16-bit
field before the caller writes
a 16-bit field. The store still checks that the result fits unless range
analysis proves it. If the helper writes its result only at the end,
it can write directly to the caller’s destination without overwriting
an input still in use.

In optimized builds, the worker for `vive_scale` can import reachable
definitions across package boundaries without the usual size budget.
The public header and calling convention stay the same. Cold and opaque
calls stay external, and the usual provider and saved-state rules apply.
To preserve the C compilation settings of another source file, add
`separate = ["arithmetic.vive"]` under `[native]`. Use the package-relative
paths shown by `VIVE_ORIGIN`. Calls from other sources to that file's
shared workers keep their external ABI, even under `local`. Within the
file, ordinary imports still apply. The setting governs generated C
units. It does not change which workers go into an `inline` header.

If scalar and vector workers need different compilation settings,
share the list of operations and generate each group in its own
source file. For example, put this declaration in `ops.vive`.

```text
pub codes Steps columns amount:u8
  Red 2
  Blue 3
```

In `scalar.vive`, generate one worker for each row.

```text
import "ops.vive" (Steps)
static for (member, step) in Steps
  pub fn add_{member}(x:word):word => x +% step
```

The vector source can import `ops.vive` and iterate over `Steps` too.
List only the vector source in `separate`. The file that runs a
declaration loop owns the workers it generates, even when the list
or the template comes from another file.

A short predicate such as `pub fn empty(data:bytes):bool => data.len == 0`
can be imported into a caller even when the length is unknown.
Reading the length of a byte view, typed view or slice counts as one scalar
operation. Reading its contents falls outside this rule. The
[package test](../tests/integration/packages/plan_values.py) edits
a length predicate to read an element and back again.

Importing a body makes it available to the C compiler and causes the
worker to rebuild when that body changes. In a speed-optimized build,
Vive requests early inlining when a private worker reads a view's
length and its only call site in the unit lends storage of known size.
The C compiler can then simplify the loop with the element count already known.
Shared workers and calls that loop transformations may duplicate
keep their usual inlining policy.

A host entry can also own a worker that reads or edits borrowed
storage. If the worker just forwards one call through scalar values
and loans, Vive asks the native compiler to inline that adapter into
the entry. The shared callee can stay in its own unit. This removes
one frame handoff without importing the callee into every caller.

To specialize several paths behind one public dispatcher, put the local
request on each worker. For example, suppose `decode` chooses between
two private procedures in `read.vive`.

```toml
[exports]
decode = "vive_decode"

[native]
local = ["read.vive#compact extended"]
```

In `native.local`, `native.inline` and `native.separate`, the names after
`#` may be separated by whitespace. Each name selects one concrete worker
from the same package-relative source. For example, the entry above
selects `read.vive#compact` and `read.vive#extended`.
In `local`, a worker gets a separate unit with the same import policy as a
local export. No C entry is added. Leave the dispatcher out of `local` to
avoid requesting another copy of both paths in its unit. As with other
workers, the usual small-body optimizations can still apply at call sites.

To share one implementation between two local callers, select the
worker in `separate`. Both callers keep their other local imports.

```toml
[native]
local = ["vive_read", "vive_scan"]
separate = ["read.vive#decode"]
```

Like a `local` worker selector, this gives the reachable `decode` worker
its own unit and lets it import its callees. Calls to it from other
generated C units stay external, even from the same source file. This
can save code space and isolate rebuilds at the cost of a call.
In a release build, source workers in the same host link pass
read-only scalars and references directly. An edit or output still
receives the original place. Packed callers keep the archive ABI.
No public C export is added. Both forms of `separate` leave header
inlining to the `inline` policy.

To let two workers share local callees and still let the C compiler inline
those calls, group their source names in `together`.

```toml
[native]
local = ["read.vive#first indexed"]
together = ["read.vive#first indexed"]
```

Each string groups workers from one source file. In release library builds,
the first live worker names the object. `together` does not export a worker
or cause an unused worker to be linked. Public wrappers and the grants for
each entry stay independent. The group must agree on floating-point and
inlining policy and on the definitions it imports. When two workers have
different policies, the diagnostic names both workers and the first
difference. Keep them in separate groups if their requirements differ.
Each name can occur in just one group. Programs and package archives
keep their usual placement.

Keep `separate` on workers whose callers must use the external ABI. They
can share an object through `together` and each keeps its own direct and
prepared calls. A group cannot both define a worker and import it through
a separate ABI. Workers with shared disposers, incoming saved banks or
exported literal tables also need independent units.

Use this when local callers share substantial work and are built with the
same native flags. The shared object can reduce code size. Editing either
worker rebuilds that object, and the C compiler can choose different call
sites to inline. Compare the hot paths on the intended target.

At a loop call to a worker with many arguments, the compiler can prepare
a private frame once per caller activation. It holds retained input values
and addresses of slots, including mutable outputs. Each invocation supplies
its own window descriptors and varying inputs. A selected worker shares
one frame layout across its callers. An edit that changes the layout
updates the affected callers and provider through the normal recipe cache.
The frame entry is private to the native link. The ordinary entry can
construct the frame for a single call.

The [planner](../Vive/Core/Native/BoundWorkerPlan.lean) first tries to
fit the remaining arguments and frame pointer in six registers. For a
wider call it estimates how many stack arguments disappear even with
eight argument registers. It charges one setup store per captured field
and one load per scalar or reference on each call, including scalars
passed by address. It prepares the frame if two calls save more
stack stores than that cost. Short loops may finish before those savings
materialize.

Borrowing an array or buffer cell creates a reference in the destination
slot. On refusal it writes no slot. The [write summary](../Vive/Core/WrittenSlots.lean)
lets other views keep their address and length across the borrow.
Later writes through the reference have their own effects.

For shared runtime types and public objects, the frame holds typed pointers. The worker
reads each pointer when it needs the slot. A pointer to a private type is
opaque across units. The provider gives it its local C type on entry.

The cost model estimates argument register pressure on x86-64 and
AArch64. The private direct ABI passes a retained scalar or reference
as one operand and a writable slot or view descriptor as one pointer.
The planner considers signatures wider than eight such operands. It
looks for a layout whose frame pointer and remaining inputs fit within
six registers. This estimate affects selection at compile time.

### Inline a helper at its Vive call sites

Suppose a hot loop in `read` repeatedly calls `decode`. If profiling shows
the call is costly even with both bodies in one C unit, request inlining
of the helper.

```toml
[native]
local = ["vive_read"]
inline = ["read.vive#decode"]
```

`local` lets the caller import eligible bodies. You can omit it when
the unit already contains `decode`. The file and procedure selector
applies to local copies, including those in an inline header. It adds
no export, imports no code and leaves separate calls external. Changing
this selection reuses the link plan and updates the affected objects.

The same selector works for `decode(edit rows[i].cells[j], value)?`.
Vive carries the request through the workers that check the indices, lend
the fields and pass the arguments to `decode`. The checks and both exits
stay in place. You only name `decode`. Its ordinary callers keep their own
inlining policy. The [image example](../tests/integration/packages/queue/image.vive)
uses this pattern to change one pixel and return its previous color.

### Limit an inline request to one entry

A helper can make one caller faster and another slower. Use
`native.inline_in` to choose which entry gets the request.

```toml
[native]
local = ["lib.vive#twice"]

[native.inline_in]
"lib.vive#twice" = ["twice", "bump"]
```

In this [example](../tests/integration/packages/helpers/lib.vive),
`twice` calls `bump` twice. Listing `bump` requests inlining its local
copy. Listing `twice` requests inlining the worker into its own entry
point, for example the function that executes a bound call. Another
entry that uses `bump` keeps its own policy. To request the local copy
of an imported helper, use its package identity, path and procedure
name, such as `"std@1/bit_count.vive#bits_count_ones"`. The selector
applies when that body is present in the entry’s planned closure.

Use a file and procedure for the table key. A bare name in the list
selects a procedure in that file. For another file, write
`"arithmetic.vive#bump"`. Scoped and package-wide requests combine.
The entry and its callees still need to be in the same compilation
unit. A scoped request alone adds no copies or exports.
Changing the list reuses the link plan and rebuilds only affected
objects, including a shared object if it contains the selected entry.

For speed builds, Vive asks GCC or Clang to inline eligible calls
before deciding how to optimize the caller. Cold or recursive procedures,
workers requiring saved banks, and workers with multiple frame variants
keep their existing policy. Stepping and size builds keep their usual
native behavior. Check the larger program too. Inlining can increase
code size or make a different caller slower.

### Inline an export in a C or C++ caller

Select the public C symbols in the package manifest.

```toml
[exports]
scale = "vive_scale"

[native]
inline = ["vive_scale"]
```

The generated header includes the checked procedure and its local callees. Each
may use scalars, fixed arrays, `repr C` products, references, slices
and typed views of those values, and borrowed byte views. Plain records
and variants used only inside the worker need no `repr C` annotation.
For example, an inline [spread editor](../tests/integration/packages/queue/image.vive)
hands off two images while keeping the page binding. If the editor
faults, the header cleans up the remaining binding, including its active arm.
The public parameters and results still follow the C layout rules. Inline calls
retain alignment and overlap checks. A typed entry checks how many
complete elements fit from the given address before multiplying the
count by the element size. An empty view may have a null address.
The [`elements_open_iff` proof](../Vive/Core/ByteRanges/AddressWord/Extent.lean)
relates this count limit to opening the exact byte range. On a flat
target with equal address and count widths and null at zero, unsigned
`0 - address` counts bytes through the last address. It gives null
a capacity of zero. The same calculation works for typed views after
checking alignment and dividing by the size of one element.
The [C reader](../Vive/C/Objects/Public/Parser.lean) checks that the
pointer, count, size and alignment all refer to the same argument.
It recognizes the [range helpers](../Vive/C/Views/Runtime/Elements.lean)
in the active runtime header. For `guard data[..key.len] == key`, it
checks that the new range and its guard use the same parent, offset
and length. It interprets the standard C `memcmp` result. The host supplies live
storage of the declared length.

In a test such as `guard data[..4] == "RIFF"`, the
[worker certificate](../tests/integration/object_views/README.md)
also checks every byte of the embedded literal. It covers the body of
a single worker without calls or alignment tests. Check `renderedViews`
separately for the public entry and its argument and result pointers.

Restricted fields in slices are
checked on entry. Raw views check fields when reading an element.
An inline procedure can [read a shared store or forward it](#forward-a-store-from-an-inline-entry)
to a worker in the library. Saved banks and concurrent execution
require a separately compiled entry. Floating-point procedures retain their checked IEEE
environment or explicitly trusted ambient policy. The package compiler
rejects unsupported selections. Add the runtime header directory to the
caller's include path, or use `VIVE_INCLUDE_DIRS` from the staged package.

If the procedure calls a C function, grant its declaring Vive module
in `native.trust`. The header declares the function with the same C
linkage and parameter types as the compiled worker. Define it once
in the host, or supply a header containing a `static inline` definition.
Taking the address of the Vive export still selects the linked entry.

```toml
[native]
trust = ["visitor@1/lib.vive"]
headers = { "visitor@1/lib.vive" = "tally.h" }
```

Name the module declaring the C function or the record with an
`allocator c` or `dispose c` provider. Each compiled or inline body
includes the headers for its calls and selected storage providers.
A store shared by several entries uses the resident record’s provider
in the unit that defines its disposer. Includes follow the unit’s C
types and precede the provider declarations, allocator bindings and
drop helpers. This lets `tally.h` refer to `vv_obj_Item`. Use a header
guard and C linkage in C++ builds. Each unit must declare every type
the provider header uses.

When importing a provider, its header can keep the public C names of
the declaring package. For example, two dependencies can each use
`vv_obj_Item` in their own headers while the application re-exports
their types as `Light` and `Heavy`. The caller then uses `vv_obj_Light`
and `vv_obj_Heavy`.

Put the header beside `vive.toml` or add its directory to the C
compiler’s include path. A staged build or caller of an inline entry
needs the same path. The direct package build tracks included files
so an edit rebuilds affected objects. Only the final package supplies
these names and grants. For checked bodies from a package archive, use
the original declaration’s module. An existing native object keeps the
provider it was compiled with.
[Inline and linked client](../tests/integration/packages/interop_exports.py)

Each reachable assembly leaf requires the declaring module's `asm:` grant.
When a family generates the leaf, that module is the one that
instantiates the family. Inspect the family and any assembly fragments
it calls before granting access. The signature omits instructions.
The header uses the caller's target and compiler flags. CPU checks still
run before entering a function that requires those features. If no variant
qualifies or the caller defines `VIVE_DISABLE_ASM`, the leaf refuses without
writing any result. The checked caller can take its portable fallback.
Assembly authors must declare every clobber, including implicit writes to
parts of registers, and use labels that tolerate duplication by the compiler.

Use a read-only `slice<T>` to read rows from Vive or from the host.
In the [last-span example](../tests/integration/native_assembly/segments.vive),
`%[entries]` is the address of the first `Span` and `%[entries_len]`
counts spans. The caller checks for an empty slice before the leaf
reads the final row. The same slice feeds the portable fallback.

The element can be a plain native scalar, fixed array, or `repr C`
record. Use the declared stride and field offsets, including padding.
An integer field has no authority to read another allocation. If a
row describes a borrowed byte range, use [`slice<bytes>`](#borrow-several-byte-regions)
to have the native entry check each range.

A private assembly procedure with no inputs or outputs may list just
its targets. It succeeds if one of them is available. For example, the
[lane probe](../tests/integration/native_assembly/lanes.vive) branches
on this result without executing an instruction in the probe. It uses
the same grant and feature checks as an assembly implementation.

### Call a function or macro from an existing C header

If the function returns data or a status directly, name its return convention
after the symbol. This [catalog](../tests/integration/packages/header/lib.vive)
uses an existing [header](../tests/integration/packages/header/catalog.h).

```vive
extern c noescape fn locate(data:bytes) -> key:word = key_at(const char*) nonnull
extern c noescape fn read_key(key:word) -> code:word = .code(const Key*) value
extern c fn match_key(code key:word) = key_match(_, const Key*) zero
```

The first call passes the byte address and length to `key_at`. A null
pointer takes the refusal exit. Otherwise the address becomes a word,
which the next two calls convert to a pointer to a read-only `Key`.
The underscore keeps the integer argument unchanged. Trailing unchanged
inputs can be omitted from the hint list.

| Convention | When the Vive call succeeds | Fresh result |
| --- | --- | --- |
| `value` | Always | Scalar data, including zero |
| `nonnull` | Returned pointer is non-null | Address as a word |
| `nullable` | Always | Address as a word, including zero for null |
| `zero` | Integer is zero | None |
| `nonnegative` | Signed integer is at least zero | Optional word |
| `end(view)` | Returned address equals the end of the given byte view | None |
| `void` | After the function or statement macro returns | None |

Use the same [trust and header settings](../tests/integration/packages/header/vive.toml)
for inline and linked entries. With a return convention, the native compiler
sees the header's declaration and an ordinary call, even for a function-like
macro. Without one, the provider uses Vive’s boolean return and staged outputs.

#### Share a word between native workers

```vive
extern c noescape fn read_cursor() -> value:word = cursor thread_local
extern c noescape fn replace_cursor(next:word) -> previous:word = cursor thread_local
```

Each thread starts with its own zero. The first call reads the word and the
second exchanges it, returning the old value. Use `global` on both bindings
for a shared word with acquire reads and acquire-release exchanges. The
linked image, declaring module, storage mode and name identify the cell,
even across separate translation units. Grant the declaring module as usual.
Neither mode needs a C header. Storing a handle does not retain its owner.
Restore scoped state on both exits.

#### Read a member or constant from a C header

Here `read_key` reads the `code` member through the header’s own `Key` type.
The [same catalog](../tests/integration/packages/header/lib.vive) uses a
default key when a valid cursor has no selection.

```vive
extern c noescape fn selected(cursor:word) -> key:word = .key(const Cursor*) nullable
extern c fn fallback() -> find:word = address default_key nonnull
extern c fn defaulted(find:word) -> key:word = *find nonnull(const Key*)
extern c fn versioned() -> present:bool = defined CATALOG_VERSION value
extern c fn version() -> n:word = const CATALOG_VERSION value
extern c fn key_bytes() -> size:word = sizeof(Key) value
extern c fn key_alignment() -> width:word = alignof(Key) value
```

A null cursor refuses before any member access. For a null `key` member,
`nullable` succeeds with zero and `nonnull` refuses. `defined` returns one
even if the macro’s value is zero. `const` reads a named scalar or pointer.
`address` takes the address of an object or function. Here
`defaulted(fallback()?)?` calls the default provider through that address.
`sizeof` and `alignof` return the named type’s size and alignment in bytes.

Each form takes a single C identifier. The declaring module needs a native
grant. The host is responsible for the actual types and pointer lifetimes.
Reading a pointer neither transfers ownership nor extends its lifetime.

#### Receive lengths and values by address

When a C function takes the length of a byte view by address, use
`len:T*`. Here both counts change. The signed status and the two
counts come back in the same order as in the
[executable client](../tests/integration/packages/header/client.c).

```vive
extern c noescape fn read_key_bytes(edit dst:mutbytes, src:bytes) -> status:i32, written used:word = unpack(len:Count*, len:size_t*) value
```

The call passes the original byte addresses. For each marked input,
Vive initializes a local of type `T` to the view's length and passes
its address. The native compiler checks that `T` has the unsigned
range of `size_t`. The updated counts follow the native return, if
any, as fresh words in view order. The views keep their original
lengths. A provider can report a required capacity greater than the
available space. It must keep its accesses inside the original bounds.

Use `value` when you need the exact status and counts even on an
error reported by the provider. With `zero`, a nonzero status refuses
and the caller receives no fresh counts. Neither convention undoes
writes to the borrowed bytes.

Use `out:T*` when C writes a fresh scalar through a pointer.
Put it where the pointer appears in the C call. No Vive input
is needed for it. In this example from the
[header catalog](../tests/integration/packages/header/catalog.h),
two Vive inputs supply five C arguments.

```vive
extern c noescape fn rank(src:bytes, base:u32) -> key:word, delta:i64, used:word, half:f64 = rank_key(out:Delta*, len:size_t*, _, out:double*) nonnull
```

The C call is `rank_key(&delta, data, &used, base, &half)`.
The initial `used` is the length of `src`. The two fresh scalar
locations have no initial value. On success, the caller gets the
pointer from the C return followed by `delta`, `used` and `half`.
On a null return, all four destinations retain their old values.
The provider must initialize every fresh scalar on success and
must not retain these addresses. The same hints work when the
first Vive input supplies a function pointer.

If C reads an initial value through a pointer, use `inout:T*`.
It copies the next input into a temporary and returns the updated
value separately. For a pointer stored in that temporary, use
`T**` or `const T**`. The latter lets C update the pointer while
keeping the object it points to read-only.

```vive
extern c noescape fn advance(left:i64, cursor:word) -> rest:i64, next key label:word = key_step(inout:ptrdiff_t*, inout:Key**, out:Key**, out:const char**) nonzero
```

Here C advances a cursor and returns an entry with an optional label.
`nonzero` accepts any nonzero integer status. A null label becomes
zero in the result. When the iterator returns zero, the call refuses
and all four destinations keep their previous values. The [caller](../tests/integration/packages/header/lib.vive)
can still compare the new count and entry with the original inputs.

For a native `double`, declare an `f64` input or a `value` result of type
`f64`. Use `f32` for `float`. The bridge copies the representation in
each direction, preserving signed zero and NaN bits on the supported hosts.

An address in a word carries no ownership or lifetime proof. Keep raw bindings
private, check any conversion to a narrower C parameter and wrap owned handles
in a resource with the correct disposer. Use `noescape` for byte views. The
provider may not retain their storage after the call or unwind through Vive.

### Give C a stateless callback

A package can supply a finalizer or a deferred action to C. The
[catalog example](../tests/integration/packages/header/lib.vive)
returns a function pointer that accepts one `Key *`.

```vive
extern c noescape fn key_callback() -> fn:word = callback(Key*) void via advance_key
```

Vive emits a private `void (Key *)` entry in the declaring unit.
Each call passes the supplied pointer as a word to `advance_key` and
discards the checked status. The worker takes one word by value, has
no captures or outputs and can be private. The getter needs the
declaring module’s native grant and the header defining `Key`. C can
retain the pointer while the module stays loaded. The caller must
meet the worker’s memory and threading requirements at every call.

When a C parameter takes a callback pointer, use `fn:Action` for its
function pointer typedef. The emitter casts the corresponding word
through `uintptr_t` to that exact type. For
`typedef void (*Action)(Key *);` the catalog uses
`key_deliver(Key*, fn:Action) void`. The supplied address must be
callable with the stated signature and lifetime.

If a C function fills a header-defined object and the caller needs a
pointer member, use `out:Type*.member`. For example, the
[catalog fixture](../tests/integration/packages/header/lib.vive) passes a
local `Match` to `key_info`.

```vive
extern c noescape fn match_key_info(key:word) -> found:word = key_info(const Key*, out:Match*.key) nonzero
```

C determines the size and alignment of `Match`. On a nonzero return, the
worker publishes its `key` field as an address through `uintptr_t`. On
refusal the member is never read. The pointer's lifetime is the host's
responsibility. The projection requires a fresh word output, a typedef
name and a member name.

### Call a C function supplied at runtime

Use this form when the host already has a function pointer with a known
C signature. The [catalog example](../tests/integration/packages/header/lib.vive)
uses the same lookup for a fixed function and one chosen by the host.

```vive
extern c noescape fn locate_by(fp:word, data:bytes) -> key:word = *fp(const char*) nonnull(const Key*)
```

The [caller](../tests/integration/packages/header/client.c) passes
`(uintptr_t)key_at` as the first word. Vive calls it through
`const Key *(*)(const char *, size_t)`. The first hint describes `data`.
A null function address or null key refuses and leaves the caller’s
result untouched. With `nullable(const Key*)`, a null key succeeds and
returns zero. Both pointer modes require the exact C return type.

For `value`, Vive derives the C type from the scalar or public C product. Use an
explicit scalar name when the C declaration uses a different scalar type, such as
`value(size_t)` for a word result. The `zero`, `nonzero` and `nonnegative` modes call a
function returning C `int`. The usual byte counts, floating-point
representations and `len:T*` outputs apply.

<!-- vive:check -->
```vive
pub record Item repr C tag:u32 stamp:word derive copy forget
extern c noescape fn apply_item(fp:word, item:Item) -> copy:Item extra:word = *fp(_, out:uint64_t*) value
```

Here the function address has type `vv_obj_Item (*)(vv_obj_Item, uint64_t *)`.
The caller passes and receives the generated product by value. A separate
pointer receives `extra`. When a library uses its own record, use a host
adapter that calls the library with its exact native declaration and builds
the generated product field by field. The trusted provider must respect
any restrictions on the values of those fields. [Caller](../tests/integration/packages/header/client.c)

Use the same origin grant as for a named provider. A custom type such
as `Key` needs a header. Standard scalar types and `void*` do not.
No C symbol named `fp` is declared and no runtime loader is involved.

A `noescape` call can pass a scalar or `repr C` object by address.
Use `ref<T>` for a read and `edit item:T` for a write. A `const void*`
or `void*` hint converts the address of the original object. With no
hint the function sees a pointer to its native storage type. The
provider must respect the object's representation and access rights
throughout the call.

To lend an exclusive range, declare `edit rows:mutview<T>` without a
pointer hint. C receives a writable element pointer and a `size_t` count.
Every field of `T` must admit all bit patterns. Both exits preserve the
view and any edits. See [typed C providers](../tests/integration/object_providers/README.md)
for clipping, layout and lifetime requirements.

If a callback can change a resident field through a host handle, pass
the field or its containing object as an `edit` input through every
intervening call. For example, [`refresh_item`](../tests/integration/packages/header/lib.vive)
lends `item.stamp` to a provider that invokes a handler on the same
object. After the handler returns, the caller reads the updated stamp.
A handle alone does not declare a write. The compiler can reuse the
previous value, length or membership of a place omitted from the call.

**The host is responsible for the address.** A word cannot prove that
it holds executable code of the declared type. Keep the binding private,
obtain the function and any borrowed objects from a trusted host, and
keep the code and objects alive through the last call. The native
signature, including pointer qualifiers, must match exactly. A callback
must return normally and honor its declared effects. Use a host adapter
for an incompatible calling convention or a C++ member pointer.

An exported wrapper that accepts a raw address also gives its callers
a choice of native code. Where that choice belongs only to the host,
take an opaque [host receiver](../tests/integration/open_interface/README.md#borrow-from-the-receiver) instead.
Have its method lend the table of function addresses and associated
data from the same receiver. Keep the routines that accept raw words
inside the trusted module.

### Pass a byte address without its count

Some readers and writers expect a single pointer and return the first
address after the bytes they processed. Keep the whole byte view in
Vive and pass just its address with `data:char*`. For a read-only
input use `data:const char*`.

```vive
extern c noescape fn serialize(fp:word, item:ref<word>, edit data:mutbytes) = *fp(const void*, data:char*) end(data)
```

This function has C type `char *(*)(const void *, char *)`.
`end(data)` succeeds when the returned address is exactly one past
the view. For an empty view it must equal the start address. Both
`data:` and `end` also work with named functions.

**Establish the size before calling.** The count stays in Vive. The
endpoint comparison cannot prevent a native overrun or undo writes.
The [example](../tests/integration/packages/header/lib.vive) checks
that the destination has room for the one-byte key. Passing two bytes
instead makes the call refuse after the first byte was written.

### Borrow a native allocation

When an owner already keeps a native allocation alive, declare the two
fields that describe its initialized bytes. For example, `PagePin` in
the [allocator example](../tests/integration/allocators/pins.vive)
releases the page when the owner goes out of scope.

```vive
pub opaque mobile record PageOwner pin:PagePin address extent:word
extern region fn page_bytes(edit page:PageOwner) -> data:mutbytes@page = address extent
```

Calling `data := page_bytes(edit page)?` borrows the storage in place.
No C function is needed to return the view. Add `pub` before `extern`
to let another module call it. Keep the owner opaque and noncopyable.
While `data` or a view derived from it is live, the caller cannot
inspect, move, lend again or drop the page. Other fields of a larger
object containing the page remain usable.

To edit adjacent parts of a larger allocation, take a window first.
For example, after `pair := edit data[base, length]`, pass
`pair[0,cut]` and `pair[cut,count]` to the same call. The shared
boundary proves the windows disjoint. Both must fit. Use
`byte_view_mut<T>` from `byte_views` for aligned, whole elements.

Grant the module that defines the owner and loan. The example also
grants its C allocator and disposer.

```toml
[native]
trust = ["region:pins@1/pins.vive", "pins@1/pins.vive"]
```

The [checker](../../proofs/lean/ViveProofs/Packages/Grants/Region.lean)
establishes which fields and owner the loan uses. A nonempty range
refuses on null or address overflow. The trusted module must ensure
the range is live, initialized, writable and exclusively available
until the last derived loan ends. Use zero extent for storage that
has no initialized bytes yet.

#### Return views of an owned region

A procedure can borrow a page from inside a record and return views
that keep the record live. This [example](../tests/integration/allocators/pins.vive)
stores a table of keys followed by one flag per key.

```vive
import std.byte_views (byte_views_mut)
pub mobile record Book page:PageOwner

pub fn columns(edit book:Book, count:word) -> keys:mutview<u32>@book, flags:mutview<u16>@book
  boundary := count * sizeof<u32>()
  data := page_bytes(edit book.page)?
  return byte_views_mut(data, count, boundary, count)?
```

The result types tell `byte_views_mut` which element types to use.
In the body the loan belongs to `book.page`. At the call site both
results keep the **whole book** borrowed. Once the last view ends,
the caller can edit or release the book. The two tables stay in
the allocation. If either table fails to fit, neither view escapes.

To lend storage to a native caller, use the status ABI. In C the
output descriptors are `vv_bytes` and `vv_mutbytes`. A byte view
counts bytes. A returned typed view counts elements. Each element must
have a C layout that accepts every bit pattern, since a host may read
it directly. The [layout check](../Vive/Core/IR/ObjectQueries.lean)
visits each distinct record specialization once. Size, alignment,
field validity and generic object requirements reuse the same traversal.
Padding stays outside the fields a program can access.
With `VIVE_CPP_SPANS`,
the [C++20 caller](../tests/integration/allocators/pins.cc) uses typed
ranges and the same allocation.

```cpp
namespace v = vive::borrowed;
v::mutview<uint32_t> keys;
v::mutview<uint16_t> flags;
if (!v::vive_columns(book, count, keys, flags)) return false;
```

The host must keep the owner and storage live and at the same address.
End every loan before editing, moving, releasing or borrowing the
owner again. This applies to every copy of a view, including spans
saved in callbacks. The C++ adapter rejects temporary owning inputs,
but it cannot track the lifetime of a saved pointer. A native caller
must also respect the object layout and each view's count.

#### Edit typed rows in place

If the host owns an array of initialized C objects, use the number
of **elements** as the extent. The element must accept all bit
patterns. Padding between fields is allowed.

```vive
pub record PageRow repr C tag:u8 count:word derive copy forget
extern region fn counters(edit page:PageOwner) -> rows:mutview<PageRow>@page = address extent
```

With `rows := counters(edit page)?`, the expression
`rows[i].count += 1` updates the original object. Opening checks
alignment and that the entire byte range fits. It makes no copy and
holds the owner's exclusive loan. See the [native caller](../tests/integration/allocators/pins.c)
for two padded rows and invalid ranges.

#### Lend immutable rows

Use a reference to the owner and return a `slice<T>` for shared reads.
The extent field counts **elements**. For flat bytes use `slice<u8>`.
For noncontiguous storage use `slice<bytes>`.

```vive
pub opaque record PageTable pin:PagePin address count:word
extern region fn page_table(table:ref<PageTable>) -> rows:slice<bytes>@table = address count
```

Here `address` points to the first `vv_bytes` descriptor. A caller
opens `rows := page_table(&table)?` and reads `rows[i]` to borrow
the selected bytes. Opening checks the outer array's address,
alignment and extent in constant time. The grant covers each
descriptor and its bytes. Keep them valid and immutable through
the last read, even during a callback. Owners may also lend
plain C elements that accept every bit pattern.

### Keep one value at a stable address

A trusted storage provider can move a value into vacant storage and
lend it back without copying it. These declarations require a
`region:` grant for their defining module.

<!-- vive:check -->
```vive
pub opaque record Location<T> address:word
extern region fn publish_at<T>(address:word, take value:T) -> dispose:word ! value = initialize
extern region fn resident_at<T>(pin:&Location<T>) -> item:&T@pin = address
```

Supply vacant, exclusively owned storage with the native size and alignment
of `T`. The type must be mobile and have an implicit
disposer. A null, misaligned or wrapping address refuses and leaves
`value` with the caller. Success transfers it and returns a function
address. Call that function as `void (*)(void *)` exactly once with the
original address, after the last loan ends and before releasing the
allocation or unloading the library. It drops the value's contents.
The provider owns the storage and must keep it initialized, in place
and immutable through every read.

For direct construction, declare an adapter with `= initialize via producer`.
The adapter takes the address and a shared seed. Its worker borrows that seed
and returns a fresh mobile value with a disposer. The adapter checks the
address before invoking the worker and passes the vacant storage as its
result slot. Field edits and borrows inside the producer use that same
storage. For example, [`make_resident_row`](../tests/integration/allocators/pins.vive)
checks the address of its first field while building the row.
Only success publishes the disposer. On refusal or fault the location
remains vacant. Its bytes may have changed.

<!-- vive:check -->
```vive
fn make_number(seed:&word) -> value:word
  n:word := seed
  return n

extern region fn fill_number(address:word, seed:&word) -> dispose:word = initialize via make_number
```

To measure the emitted type, including a variant, use an empty buffer
to select its element type. The query reads no elements and needs no
allocation.

<!-- vive:check -->
```vive
extern region fn native_layout<T>(witness:&buffer<T>) -> size alignment:word = layout

fn storage_size<T>() -> size alignment:word
  using witness:buffer<T> := ..0
  size alignment = native_layout<T>(&witness)?
```

`Location<T>` illustrates the layout of the lending record. A record
holding only an address does nothing to keep the allocation alive.
Arrange for the pin or an enclosing owner to retain it.

```vive
extern region fn address_of<T>(value:&T) -> address:word = location
extern region fn first_byte(data:bytes) -> address:word = location
extern region fn at_word<T>(anchor:&word, address:word) -> item:&T@anchor = location
```

`address_of(&row.field)?` gives the address of that field, including
the descriptor itself for a collection. `first_byte(data)?` gives the
view's data pointer even when its length is zero. An address word
carries no reference. A callback that replaces the owner or grows a
collection can invalidate it. `at_word` checks the address as for
`resident_at` and ties the returned reference to a shared anchor.
The provider must know that the address holds a live `T` throughout
that loan. Prefer keeping these declarations private and exposing
operations on the actual owner. The [pinned window example](../tests/integration/allocators/pins.vive)
pairs initialization with its [C disposer call](../tests/integration/allocators/pins.c).

### Edit a live resident

Use an [edit block](../../surface/spec/SPEC.md#edit-a-native-object-at-its-address)
for a local operation. To reuse an existing worker, declare an adapter
that substitutes an address word for each mobile object it edits.

<!-- vive:check -->
```vive
record Log entries:buffer<word>
fn append(edit log:Log, value:word)
  entry := value
  buffer.reserve log.entries 1 ?
  buffer.put log.entries entry ?
extern region fn append_at(address value:word) = edit via append
```

**The region grant makes the caller responsible for each address.**
It must point to an initialized, aligned object of the worker's exact
type. Keep the storage fixed and exclusively accessible until the
synchronous call finishes. This includes callbacks and finalizers.
Exclude overlaps with the other edited objects, arguments and live loans.
The adapter passes the address directly and does not validate it.

Both ordinary exits retain the object, including edits made before a
refusal. Other arguments and results follow the worker's frame in order.
Only a terminal fault unwinds the worker's live owners. The adapter
then puts an empty value in each addressed object and propagates the
fault. The enclosing owner can still run its normal disposer.

If the worker can fault, the compiler checks that it can construct
this empty value without allocation. Buffers and sparse tables are
empty. Arrays and records with accessible fields initialize their elements
and fields recursively. A variant with accessible constructors uses its
first case. An opaque type needs `derive zero`. Declared integer overrides
apply and every integer must fit its range. A nonempty cell has no such
replacement.
The [window example](../tests/integration/allocators/pins.vive) retains
an open window on refusal and restores the closed case on fault.

### Borrow several byte regions

A `slice<bytes>` input borrows a C array of `vv_bytes` descriptors
and its element count. In Vive, `block := entries[i]` borrows one
immutable byte view. Keep the array and every nonempty region live for
the entire call. Read-only regions may overlap each other. On entry
the wrapper checks the array and its regions against every writable
argument and output. For a mutable view, the wrapper computes the
endpoints once and reuses them for every row. If you only need a few
adjacent rows, lend just those descriptors.
A zero-length region can have a null pointer.
Byte accesses still check the selected region's length.

Inside a procedure, `parts:bytes[] := [header payload[..n]]` captures
a fixed list of borrowed byte views in source order. Each window checks
its bounds when acquired. Index `parts[i]` or pass the list directly
to a helper taking `bytes[]`, as in `selected([header payload[..n]], i)?`.
The table occupies storage in the caller's frame and
retains its lenders through the last derived read.

For a table of native objects, include the standard module `byte_views`.
Once the host supplies the regions, one expression borrows the selected
region without an element count or copy.

<!-- vive:check -->
```vive
import std.byte_views (byte_view)
record Entry repr C key:word active:bool derive copy forget

pub fn read_key(parts:slice<bytes>, i j:word) -> key:word
  rows := byte_view<Entry>(parts[i])?
  row := rows[j]
  return row.key
```

The region must start at an aligned address and contain a whole number of
entries. The read checks the selected entry’s fields. The descriptor table and
its nonempty regions must remain live and immutable during the call.

### Pass an export to a C++ template

For an inline export, a function-like macro routes `vive_scale(x, &result)` to a private
`static inline` implementation. The host compiler decides whether to inline
the call. `&vive_scale` and `(vive_scale)(x, &result)` use the external
symbol, which remains in the library. Use `VIVE_INLINE_FN(vive_scale)` to
pass the local function to a C++ template or a C callback. It has the
same parameter types and success result as the external function. Its
address is local to one translation unit. Recompile callers when the
generated header changes.

A helper can take the name of any concrete export and call
`vive::entry<Request>`. The pointer has the original signature. It selects
the header body when one is visible here and the public symbol otherwise.
The choice is made at compile time. Include the desired headers before
the first use.

```cpp
#include "vive_abi.h"
#include "package.h"

template<auto Request>
bool run(uint64_t x, uint64_t *out) {
    return vive::entry<Request>(x, out);
}
```

For example, `run<vive_scale>(x, &out)` follows the same selection as
`vive_scale(x, &out)` even if a later build changes which workers are
inline. Use `&vive_scale` when you need the stable external address.
Selection is local to a translation unit and requires C++17.

With C++20 and `VIVE_CPP_SPANS`, you can also select a concrete
`vive::borrowed` adapter. Pass a `std::span` when forwarding a raw
array through a pointer. A typed buffer or slice parameter takes a
live lvalue with the required permissions. For example,
`vive::entry<vive::borrowed::vive_grow_image>(pixels, 3)` edits the
original buffer. A temporary buffer cannot serve as its lender.
[Split-header example](../tests/integration/packages/queue/length.cc) ·
[Borrowed byte example](../tests/integration/packages/queue/client.cc)

If a hot floating-point call stays out of line, check the caller's rounding
and contraction settings. For a function that should follow Vive's strict
settings, enclose its definition between `VV_IEEE_STRICT_BEGIN` and
`VV_IEEE_STRICT_END` from `ieee.h`. These settings affect the caller's
own arithmetic too.

### Keep private state between C or C++ calls

Use one `edit state:slots<T>` input per persistent store. A call can
edit several stores of the same or different types. Pass one handle
per store in input order, interleaved with the other arguments.
Each store stays live on both ordinary exits. Its residents must
support disposal and contain no call-scoped loans. Auxiliary banks
belong to one call.

For a single resident, include `slot_state` in the standard modules.
The [queue example](../tests/integration/packages/queue/) keeps a deque
of heap owners. Resetting the handle releases any items left in the
queue. Use `Deque<word>` to store scalar values directly.

```vive
import std.slot_state (EnsureState)
pub fn queue(edit state:slots<Queue>, push value:word) -> out:word
  expand EnsureState state (new_queue()?)
  edit.call operate state 0 push value out ?
```

`EnsureState` is for handles that store a single item at slot zero.
An empty handle calls `new_queue()` once. Later calls skip construction
and reuse the queue. If the constructor refuses, the handle stays empty.
If installation fails, `state_install` disposes of the new item. Either
failure allows a retry. To install an item you already own, call
`state_install(edit state, move item)?` directly. An occupied slot
refuses the new item and keeps its resident.

The editor retains the resident on both ordinary exits. Refusal keeps
edits already made and leaves the caller’s scalar result pointers untouched.

An empty store such as `slots.init state 0 ?` starts with no backing
allocation. An empty `slots<T>` field in a record constructed with
`..0` has the same behavior. Both sparse storage layouts can initialize
the descriptor directly, even when the native compiler keeps the growth
function out of line. When an all-zero local record goes directly into
a larger product, the compiler can initialize the field there. An
intervening edit or loan of the local prevents that substitution.

For several residents, choose when to reserve space and what to do
with a refused item.

`entries.state_reserve_index(i)?` makes index `i` addressable. It leaves
occupied slots and holes alone. A nearby index can double the capacity.
A distant one grows it to `i + 1`. If that sum overflows or the
allocation fails, the call refuses. For a known count of slots, use
[`expand ReserveSlots entries count`](../std/owned-vector.md).

| Operation | If the index is occupied | If the index is out of range | Who owns the new item on refusal? |
| --- | --- | --- | --- |
| `slots.put` or `state_put` | Refuse | Refuse | The caller |
| `state_insert` | Refuse | Refuse | The worker drops it |
| `state_store` | Drop and replace the old item | Try to grow | The caller |

Like `vector_push_reserved`, `state_put` takes an item and returns it
on refusal. Keep a named item for a retry, or pass a fresh expression
and let Surface release the refused item. Compare both forms of
cleanup in the [pin example](../tests/integration/allocators/pins.vive).

```vive
import std.slot_state (state_insert, state_put, state_reserve_index)
methods state_reserve_index
pub fn keep_pins(edit pins:slots<PagePin>, next:word)
  pins.state_reserve_index(0)?
  state_insert(edit pins, 0, claim(0)?)?
  pins.state_reserve_index(next)?
  state_put(edit pins, next, claim(1)?)?
```

If `next` is zero, the occupied slot refuses the second pin. The
caller disposes of that temporary. The first pin stays in the store.

Prefer `edit table[i] as item?` when the body needs only the resident.
This borrows it in place and leaves the slot occupied. If the body also
needs to access or grow the same table, take the item out and choose
how to handle a propagated refusal.

- `expand WithSlot table i item` from [`slot_state`](../std/slot_state.vive)
  puts the edited item back, including any partial changes.
- `expand UpdateSlot table i item` from [`acquire`](../std/acquire.vive)
  drops the item.

Both save the index once as a private word and take the resident. A
narrow unsigned index works directly. A missing resident refuses before
the body runs. On fall-through both put the item back. Keep the table and
item live and the original slot reserved and vacant. If the put
refuses, both drop the removed item. Any replacement and edits to
other slots survive.

A failed guard or a refusing call followed by `?` can reach the
handler. It goes out of scope when the expansion ends. Explicit
transfers out of the block skip both the put and the handler. These
include `return`, `fail`, `goto` and `break` or `continue` of an
enclosing loop. Handle the item before such an exit. To restore it
even when a worker returns early, call the worker with `?` inside the
block. A fault follows
[Core fault cleanup](../spec/SPEC.md#disposal-and-fault-cleanup).
See [`extend_window`, `amend` and `update`](../tests/integration/allocators/pins.vive).

For a bitmap-backed store, a successful take proves that the index
exists and the slot is vacant. The native worker can put the item
back without repeating either test if both facts still hold on every
path. Moving the store into a record preserves them. An edit that can
change the slot or its index requires a fresh check.

The worker can also leave unchanged fields in the slot. For example,
editing the bytes of a detached buffer keeps its descriptor intact.
Growing that buffer can replace its allocation and requires writing the
descriptor back. [Slot restoration](../Vive/Core/Optimize/SlotRestoreProof.lean)
proves that a selected put succeeds and traces each omitted field to
the preceding take. The native implementation relies on the checked
owners keeping other writes out of the vacant slot.

In C, zero-initialize each `vv_slot_state` and pass its address.
Exports in one package share a disposer for each resident type.
The wrapper rejects conflicting handle addresses and incompatible types before
binding any handle or entering the worker. An editable handle and its
allocation must be disjoint from all other inputs and results.
Do not copy a handle. A worker fault unwinds the live owners and marks
the editable handles in that call failed. Call
`vv_slot_state_dispose(&state)` to release remaining storage and
reset the handle, including after a fault. Dispose every handle
before unloading the library.

In C++, the generated header also provides `vive::slot_state`. Pass
`state.get()` to the same exports. Destruction or `state.reset()`
disposes the handle. A move transfers ownership and leaves the source
empty and reusable. Move assignment disposes the previous destination.
The [C++ queue client](../tests/integration/packages/queue/client.cc)
passes two queues and a note store to one call, then reads each store
through its own export.

### Retain a host owner

Use `dispose via` when a Vive procedure should own cleanup.
For example, the [mutex](../std/native/mutex.vive) destroys its lock and
frees its allocation in one private procedure. The compiler checks the
procedure's word inputs and links a private entry under `vv_rt_` so
public `vive_` names stay available. It follows the procedure's native
dependencies for grants and rebuilds. Disposal has no return channel. Settle the
obligation on every exit. If the caller needs an error result,
offer an explicit close operation that unpacks the token.

An ordinary `dispose via` restores the caller’s floating-point controls on
both exits. A release worker that needs deterministic arithmetic gets
default controls even when the caller runs with a different rounding
mode. Other releases start with the caller’s controls. Accrued
exception flags survive cleanup. An explicit call to the same worker
keeps the usual entry requirements.

If the release can change controls, declare `dispose clobbers_fp c release`
or `dispose clobbers_fp via release`. The [Python package](../packages/cpython/README.md)
uses this rule for finalizers. A strict worker restores its controls
once after dropping a whole owner. Its fields share the changes until
then, including when a fault settles the surviving fields of a record
opened for editing. Integer-only callers can observe the final controls.
A cleanup worker that needs deterministic arithmetic always restores its caller.
The effect follows owned storage through separate compilation. A loan
does not release the value behind it.

Use `dispose c` when the host already supplies the release function.
A queued item can outlive the host call that created it. Keep the
host object at a stable address and represent one retained reference
with an opaque token. Only the token moves when the queue grows.

<!-- vive:check -->
```vive
import std.slot_state (state_store)
methods state_store as store
pub opaque mobile record PagePin dispose c release_page page:word
pub record Window<T> pin:PagePin rows:T
extern c fn retain page:word = retain_page

pub fn remember(edit windows:slots<Window<word>>, i page count:word)
  retain(page)?
  item:Window<word> := Window(PagePin(page), count)
  on fail drop(item)
  windows.store(i, move item)?
```

Select `std = { modules = ["slot_state"] }` and grant this module
in `[native].trust`. The [host](../tests/integration/allocators/pins.c)
implements `bool retain_page(uint64_t page)` and
`void release_page(uint64_t page)`. A successful retain owns one
reference. An invalid page refuses before the token is constructed.
If you edit a token’s fields in place, fault cleanup calls its disposer
with the current words. Keep those words valid for release throughout
the edit. Use an explicit `unpack` to take over the release obligation.

`windows.store(i, move item)?` calls `state_store`. It moves the item to
index `i`, growing the store if needed.
It drops any displaced item. On refusal the previous residents stay in
place and the caller gets the incoming item back. Here the failure
handler releases it. Resetting the store releases its remaining pins.
See [how to finish one window](../tests/integration/allocators/pins.vive).

For a temporary reference, put acquisition and token construction in
one function in the declaring module. A caller can keep the token
alive with [`using`](../../surface/spec/SPEC.md#scoped-disposal).

```vive
fn claim(page:word) -> pin:PagePin
  retain(page)?
  return PagePin(page)

fn PagePin_id(pin:ref<PagePin>) -> id:word => pin.page

fn read_id(page:word) -> id:word
  using pin := claim(page)?
  return pin.id()?
```

An importer can call `claim` and `pin.id()`. It cannot create, copy,
unpack or edit the private token. Only return a borrowed address or
handle to code that keeps its owner alive. Here `id` is a page number
that remains meaningful after release.

Releasing a host token can call back into the program. If a pair of
reads must finish before release, put both inside the same `using`
body. A helper that releases the token after the first read can change
what the second read sees. Likewise, finish any callbacks that can
replace a buffer before borrowing its address.

Use `resize(edit windows[i], count)?` to update a resident. A missing
index refuses before the call. A refusal inside `resize` preserves its
edits. The native worker can lend the row in place even if `resize`
can fault. On a fault, `resize` settles the selected row. The store
then releases the remaining rows, skipping that index. The same rule
applies to a dense buffer.

The token can contain several words, for example a store identity and
an index. The disposer receives them in declaration order. The declaring
module controls how many pins it issues. Keep C++ objects such as
`std::shared_ptr` with their host and use a key to identify the retained
reference. When many operations finish together, one pin can own their
entire batch. Independent completions need independent lifetimes.

### Grow a buffer and lend its contents

The [image example](../tests/integration/packages/queue/image.vive)
uses `edit pixels:buffer<u32>` to grow a buffer, then moves it into
the `Image` record. With `VIVE_CPP_SPANS`, pass the move-only buffer by
reference. Its `span()` covers exactly `size()` initialized elements.
Use the buffer directly where a function takes a contiguous range.
Use `pixels.empty()` to test for zero initialized elements. On a
named buffer, `pixels[i]` borrows the same element as `pixels.span()[i]`.
Keep `i < pixels.size()` and release references before the storage
changes. A const buffer gives read-only access.

```cpp
namespace v = vive::borrowed;
vive::buffer<uint32_t> pixels;
if (!v::vive_grow_image(pixels, 3)) return false;
pixels[1] = 27;

vive::slot_state store;
if (!v::vive_save_image(store.get(), pixels)) return false;
v::slice<uint32_t> part;
if (!v::vive_project(store.get(), 1, 2, part)) return false;
return part[0] == 27;
```

The projection takes `store:ref<slots<Image>>` and returns
`part:slice<u32>@store`. It lends the original elements read-only.
In C, pass a `vv_buffer_state *` for the editable buffer, a
`const vv_slot_state *` for the shared store and a `vv_slice *` for
the result. Start with a zeroed buffer handle and dispose it with
`vv_buffer_state_dispose` before unloading the library.

The same function can return several slices and references. In C++,
`v::slice<T>` is a read-only contiguous range. For a single
`ref<T>@store`, declare `const T *item` and pass `&item`. The usual
status rules apply. Refusal leaves result descriptors untouched. A
shared store also survives a fault in an edit to another handle.

End every host borrow before editing, moving, resetting or destroying
its owner. After an edit, even one that refuses, read the current
`size()` and `capacity()` and obtain a fresh span. A failed
`buffer.reserve` preserves the old allocation. Earlier edits in the
same call remain visible.

Use a buffer for a dense sequence and a slot store for an index
space with vacancies. Both can keep opaque records across calls.

### Borrow a variant payload from an opaque buffer

The [job queue](../tests/integration/packages/queue/jobs.vive) stores
several kinds of work in one contiguous allocation. Each row has a
key and one active payload. Only the payloads need a C layout.

<!-- vive:check -->
```vive
import std.record_fields (BorrowCase)
pub record Stamp repr C era tick:u32 derive copy forget
pub record Range repr C first last:word derive copy forget
pub opaque variant Payload = Mark stamp:Stamp | Sweep range:Range derive copy forget
pub opaque record Job key:word payload:Payload derive copy forget
pub type Jobs = buffer<Job>

instantiate BorrowCase(get_mark, Jobs, payload, Mark, Stamp)
```

Inside the declaring file, `jobs[i].payload.tag` identifies the active
case. It is `Payload::Mark` or `Payload::Sweep`. The [queue’s tally](../tests/integration/packages/queue/jobs.vive)
uses `array<word,Bin::*.len*Payload::*.len>` so adding a case automatically
resizes the table. These ordinals follow source order. Keep explicit
wire numbers in a separate `codes` declaration.

Select `record_fields` in the standard modules. The family declares
the following checked procedure. It borrows the field and tests the
alternative without copying the row.

```vive
pub fn get_mark(entries:&Jobs, i:word) -> result:&Stamp@entries
  selected := &entries[i].payload
  case(selected, Mark, result)?
```

With `VIVE_CPP_SPANS`, a buffer whose residents have no unrestricted
C layout gets a move-only C++20 type named `vv_buf_` followed by the
public resident name. If you re-export `Job as Task`, use `vv_buf_Task`.
It has `size()`, `capacity()` and `reset()`. The
host cannot access the rows through a span. In C use `vv_buffer_state`
and leave the allocation to Vive.

```cpp
namespace v = vive::borrowed;
vv_buf_Job jobs;
if (!v::vive_put_mark(jobs, 19, vv_obj_Stamp{{1}, {42}})) return false;
const auto *stamp = v::get_if<v::vive_get_mark>(jobs, 0);
return stamp && stamp->field_tick == 42;
```

`get_if` accepts a status export with a final borrowed reference
result. It returns `nullptr` on refusal, including a missing index or
an inactive alternative. A successful pointer is valid until the
lender is edited, moved or released. The ordinary export keeps the
resident layout in the library. Choosing `native.inline` for a getter
also places the private worker layout in the header. Rebuild callers
when that layout changes.

### Keep a value after its store changes

If work can grow or empty its own queue, finish the storage edit before
dispatch. A Vive caller can keep the detached item in a local. When
C++ needs to carry the item between calls, return it as a fresh result
and accept it back by shared reference.

```vive
fn pop_job(edit jobs:Jobs) -> key:word, body:Payload
  buffer.take jobs job ?
  unpack job key body

fn deadline(body:ref<Payload>) -> tick:word
  match body
    static for (choice, field) in [(Mark, tick), (Sweep, last)]
      choice(item) => return item.{field}
```

In `unpack job key body`, each field moves to its own destination.
All operands of a physical `pack` or `unpack` must name distinct
slots. If you repeat a slot, the diagnostic names it.

The compiler checks the generated arms of `deadline` together. If you
add another kind of work, it names the case that still needs a deadline.

In the [C++ client](../tests/integration/packages/queue/client.cc),
the snapshot lives on the stack. It needs no allocator or destructor.

```cpp
vv_val_Payload body;
uint64_t key, tick;
if (!v::vive_pop_job(jobs, &key, body)) return false;
jobs.reset();
return v::vive_deadline(body, &tick);
```

Use the status ABI and `VIVE_CPP_SPANS` for the C++20 adapter.
C callers zero-initialize a `vv_snapshot_Payload` and pass its
address. A fresh snapshot cannot be read until a producer writes it.
Products, variants and arrays must support copying and forgetting all
their contents.

For `body:Payload` or `val body:Payload`, the worker receives a copy.
`body:&Payload` lends the value in place. `edit body:Payload` changes
that value even on ordinary refusal. A fault during the edit invalidates it.

For `take body:Payload`, pass its address in C or `std::move(body)` in C++.
The carrier is usable again only on exits that return the slot. In the
[queue example](../tests/integration/packages/queue/jobs.vive),
`v::vive_claim(accept, backup, std::move(item), &tick)` consumes `item`
on success. On refusal the worker returns `item` with the backup value.
The caller’s `backup` stays unchanged. If the wrapper rejects the call
before entry, both inputs and `tick` stay unchanged.

### Own a private record in the caller

When one host object owns one Vive record, return that record directly.
The C++ owner stores it inline. A nested buffer or slot store still
owns its own allocation. This avoids reserving a one-element store
just to hold the record.

```vive
pub record Image pixels:buffer<u32>

pub fn new_image() -> image:Image => Image(..0)

pub fn row(image:ref<Image>, first count:word) -> part:slice<u32>@image
  return read_pixels(&image.pixels, first, count)?
```

The [image package](../tests/integration/packages/queue/image.vive)
also defines `resize_image(edit image:Image, count:word)`. With
`VIVE_CPP_SPANS` enabled, use the same move-only owner with regular,
inline and bound calls.

```cpp
namespace v = vive::borrowed;
vv_val_Image image;
if (!v::vive_new_image(image)) return false;
if (!v::vive_resize_image(image, 16)) return false;
v::slice<uint32_t> row;
if (!v::vive_row(image, 0, 16, row)) return false;
return row.data()[0] == 0;
```

A default C++ owner is vacant. Creating it initializes only the
disposer, even for a large inline array. Construct into it once, or
call `reset()` before replacing it. The constructor publishes on success. A reader
or editor requires a live owner from the same package. An ordinary
refusal preserves ownership and any edits already made. A native
fault releases the edited value and leaves this carrier vacant.
Destruction releases a live value. A move transfers ownership and
leaves the source vacant. Finish all loans before moving, editing
or resetting the owner.

In C, zero-initialize `vv_owned_Image`. Pass `&image` to a constructor
or editor and `vv_borrow_Image(&image)` to a reader. To release a
live value, call `image.drop(&image.value)` and clear `image.drop`.
Keep the library loaded through the last disposal.

The inline fields can be numbers, booleans, products, variants,
fixed arrays, buffers or slot stores. A store can own private elements
whose layout stays inside the library. Every reachable type must
support movement and disposal. A record cannot keep a call-scoped loan. A sealed product can
declare `private mobile record` when its fields support transfer.

#### Give the owner back to Vive

Use `take` when an export should use, replace or dispose of an opaque
owner. In the [ticket example](../tests/integration/packages/queue/image.vive),
`! newer` returns the incoming ticket if the current one has changed.

```vive
fn advance_ticket(edit current:Ticket, take newer:Ticket, expected:word) ! newer
  guard current.id == expected
  if newer.id <= current.id
    fault()
  drop(current)
  current = move newer
```

```cpp
vv_val_Ticket current, newer;
if (!v::vive_issue_ticket(3, current)) return false;
if (!v::vive_issue_ticket(4, newer)) return false;
return v::vive_advance_ticket(current, std::move(newer), 3);
```

In C, pass the address of the live `vv_owned_Ticket`. In C++, the
rvalue reference lets Vive use the same storage. Keep that storage
exclusive until the call returns, including during callbacks.

| How the call ends | Who holds `newer`? |
|---|---|
| An argument is invalid, such as an alias of `current` | The caller keeps its original owner. |
| The guard refuses | The caller gets the live ticket back in `newer`. |
| The worker succeeds | `current` owns the newer ticket. `newer` is vacant. |
| The worker faults | Both live tickets are disposed of and both carriers become vacant. |

In general, each exit that returns a taken input in its original slot
restores its original disposer there. Other exits leave the carrier
vacant. A `false` result alone does not say whether an owner is live.
Test the owner itself with `if (newer)` in C++ or `if (newer.drop)` in C.
For a bound call, bind with `newer` and supply `std::move(newer)`
on each invocation. Binding remembers the address without taking ownership.

#### Lend an owner to a host method

An open host method can lend the owner during a call.

```vive
pub interface Gallery
  fn current(self:&Self) -> image:&Image@self
pub dynamic Album = Gallery

pub fn first_pixel(album:&Album) -> pixel:u32
  image := album.current()?
  return image.pixels[0]
```

```cpp
auto current = [&]() noexcept -> const vv_val_Image& { return image; };
const auto album = v::callback<vv_obj_Album>(current);
uint32_t pixel;
return v::vive_first_pixel(&album, &pixel);
```

The worker checks the package disposer before lending the record.
The host must keep it still and live throughout the loan. End the
shared loan before [editing the record](#edit-a-mobile-record-from-a-host-method)
or [reentering a store](#reenter-a-store-from-a-host-method).

An inline entry's header declares every method of the interface. For
example, [`image_count`](../tests/integration/packages/queue/image.vive)
calls `count` on a catalog whose `cover` method lends an image and a
pin. Reading the count requires neither a live cover nor the pin's
release function.

#### Read a field without creating another owner

The same reader can use a standalone value or a field of a larger
value. Return a shared reference tied to the original input. For example,
the [print job](../tests/integration/packages/queue/image.vive) owns its
ticket and can lend both at once.

```vive
fn print_parts(job:ref<Print>) -> whole:ref<Print>@job, ticket:ref<Ticket>@job
  return &job, &job.ticket
```

```cpp
auto receipt = [&]() noexcept { return v::get_if<v::vive_print_parts>(job); };
const auto ledger = v::callback<vv_obj_Ledger>(receipt);
return v::vive_verify_print(&ledger, &number);
```

The callback forwards the job and ticket together, or refuses if the
job is vacant. To read them yourself, unpack the result.

```cpp
auto parts = v::get_if<v::vive_print_parts>(job);
if (!parts) return false;
auto [whole, ticket] = *parts;
return v::vive_print_number(whole, &number);
```

Copying a reader copies two pointers. Keep the parent alive, unmoved
and unmodified until the last use of every copy, including in callbacks
and bound calls. An empty reader or a different package's disposer
fails admission. The checks cannot detect a stale field address after
the parent moves.

In C, the shared input is a `vv_read_Ticket` by value. Supply
`vv_borrow_Ticket(&ticket)` for a whole owner. A projected result or
an explicit callback output takes a `vv_read_Ticket *`. Use a matching
generated header and library. Rebuild native consumers that used the
older pointer-to-owner form.

### Collect results in C++20

With [`VIVE_CPP_SPANS`](#pass-borrowed-ranges-from-c20), `get_if` collects
the fresh public values and loans of a status export. Pass all of the
inputs, including any objects to edit.

```cpp
namespace v = vive::borrowed;
auto page = v::get_if<v::vive_print_number>(job);
if (!page) return false;
number = *page;
```

A single scalar or public record becomes an optional. Multiple results form
an optional tuple in declaration order. A single public reference is a
nullable pointer. A single private reference, slice or window is an optional,
so a successful empty range is distinct from refusal. In an inline
entry the result storage is private to the call. Only inputs need
range checks. A linked entry reuses the C++ parameter types of the
ordinary checked wrapper. The header declares the fresh result types.
C++ instantiates the collector only for entries the caller uses.

On refusal the optional is empty. Edits the worker made to inputs
still take effect. For an owning result, supply an explicit destination.

To pass and receive native floating-point scalars, put `v::values` first.
The [queue example](../tests/integration/packages/queue/lib.vive)
returns a word, an `f32`, an `f64` and a slice.

```cpp
std::array<uint8_t, 4> row{4, 5, 6, 7};
auto result = v::get_if<v::vive_stamped_row>(v::values, row, 0.5f, 2, 1.0);
if (!result) return false;
auto [item, gain, time, suffix] = *result;
```

With this tag, an `f32` input takes a C++ `float` and an `f64` input takes a
`double`. Each result has the corresponding type. The adapter copies the
bits, including signed zero and NaN payloads. Integer slots keep their ABI
types. This applies to individual values in the public signature, excluding
record fields, references and range elements. The tag always collects the
whole result. Without it, floating scalars remain unsigned ABI words.
The collector builds one tuple from the successful call's output slots.
For a large record that already has a destination, passing that destination
directly can also avoid a record copy. Generate the header and use the
runtime includes from the same compiler build.

To supply the earlier outputs yourself, write
`v::get_if<v::vive_print_parts>(job, whole)`. This returns only the
optional ticket. To supply every output, call `v::vive_print_parts`.
To read a standalone ticket, supply a live `vv_val_Ticket` lvalue.
An edit or a transfer needs the actual owner.

For a public `repr C` record with a direct `f32` or `f64` field, call
`v::values(record)` to make an independent C++ aggregate. For example, with
`struct Scale kind:u8 factor:f32` and `members = "source"`, the two fields
of `v::native<vv_obj_Scale>` are `uint8_t kind` and `float factor`.

```cpp
namespace v = vive::borrowed;
auto raw = v::bits<vv_obj_Scale>({3, 0.5f});
auto scale = v::values(raw);
scale.factor = 0.75f;
raw = v::bits(scale);
```

Fields keep their declaration order and their C names, including escapes.
With qualified members, use `field_kind` and `field_factor` or a structured
binding. Direct `f32` and `f64` fields become `float` and `double`. All
other fields retain their ABI types. Convert a nested record separately.
Both directions copy the field values, preserving signed zero and NaN bits.
The C ABI and loans still refer to the original record type.

### Keep a version alive across a callback

When a callback can replace the current image, keep the selected image
through the last use of its pixels. In a C++20 host confined to one
thread, `vive::local_shared` holds a mobile owner at a stable address.
Moving the owner in requires one allocation. Copying the handle
retains the same storage and gives read access only.

```cpp
vive::local_shared current{std::move(image)};
{
    auto pin = current;
    v::slice<uint32_t> row;
    if (!v::vive_row(*pin, 0, 1, row)) return false;
    notify();                    // May publish a different image in current.
    consume(row[0]);             // The selected image is still alive.
}
if (auto edit = current.edit())
    return v::vive_paint_pixel(*edit, 0, 29);
return false;
```

`edit()` succeeds only for the sole handle. It leaves the slot empty
and lets a named guard edit the same object in place. At scope exit,
including on an exception, the guard puts the owner back if the slot
is empty. If a callback published a new owner there, that owner stays
current and the guard releases the old one. A refused edit leaves the
slot unchanged. An edit does not undo changes made before a refusal.

Keep the slot alive until the guard leaves scope. Finish every read
through a handle before editing or releasing it, and every write
before the guard leaves scope. A raw reference or slice doesn't retain
the allocation. If a payload has its own lifetime, retain its owner
separately. Counts are local to the thread. See the
[image client](../tests/integration/packages/queue/client.cc).

Call `current.update(make, apply)` to edit in place when possible and
create a new version while other readers keep the old one. Here
`blank()` makes a one-pixel image. The writer flips the low eight
bits of the current pixel, starting from zero if the slot is empty.

```cpp
current.update(blank, [&](auto& target, auto refs, const auto& prior) {
    uint32_t color = 0;
    if (refs) {
        v::slice<uint32_t> row;
        if (!v::vive_row(prior ? *prior : target, 0, 1, row)) return false;
        color = row[0];
    }
    return v::vive_paint_pixel(target, 0, color ^ 0xff);
});
```

The count includes the current handle and excludes any pin taken by
`update`. The two callbacks run synchronously on the calling thread.

| Handles at entry | What `apply` receives | What happens on return |
|---|---|---|
| One | The original object and an empty prior handle | Follows `edit()` above. Skips `make` and allocates nothing. |
| Several | A fresh object from `make()` and a read-only pin on the original | A true result publishes the fresh object. |
| None | A fresh object and an empty prior handle | A true result publishes the first version. |

With one handle, a false result or exception leaves in-place changes
intact. With several, the original is pinned **before** calling
`make()`. A successful publication replaces even a version installed
by a nested callback. A false result or exception while preparing a
fresh version leaves any nested publication in place. The update
returns no value. A caller that needs the operation's status can
capture it separately from the publication decision.

For a fresh version, allocating the shared node can still throw after
`apply` returns true. If a failed publication must leave an input
available for retry, keep the input in the caller and prepare any
replacement in separate storage. Capture the destination in `apply`.
Keep it alive and move the input there once `update` succeeds.

If a displaced owner's finalizer can call back into the slot, retain
that owner until publication and the transfer are both complete.
Otherwise a nested call can see the vacant slot or an unfinished
version.

### Borrow a mobile record from a host method

A host method can borrow a mobile record that requires disposal.
For a shared `job:&Print` input, a C callback receives a
`vv_read_Print` by value. C++20 can take the existing `vv_ref_Print`
and pass it to workers such as `v::vive_print_number` in the same
package. Keep the reader within the callback and preserve the loan
on success and refusal. The package supplies the domain for the
borrowed value. A nested edit still requires a disjoint target.
See [the print reader and its caller](../tests/integration/packages/queue/image.vive).

### Edit a mobile record from a host method

Each `edit image:Image` parameter gives the callback a `vv_value_Image_loan *`.
Use the loan for nested calls into the same package.

If the caller lent an entire `vv_val_Image image`, bind that exact
owner in C++20 with `VIVE_CPP_SPANS` enabled. An image borrowed by an
enclosing visit also works. This edits the original in place.
A different owner fails to bind.

```cpp
return v::with_loan(image, loan, [&](auto current) {
    return v::vive_resize_image(current, count);
});
```

If the caller lent a field such as `edit pages.left`, pass just the
loan. The host scope holds a temporary for the selected record, with
the package’s disposer. Buffer and slot allocations stay in place
unless a nested call changes them. Sibling fields can have their own
loans at the same time.

```cpp
return v::with_loan(loan, [&](auto current) {
    return v::vive_resize_image(current, count);
});
```

Here `v` is `vive::borrowed`. Use `current` only inside the visit and
let any loans into it end before the visit returns. The temporary
publishes edits on success, ordinary refusal and exception unwinding.
Use [`vive::borrowed::invoke`](../tests/integration/open_interface/README.md#preserve-host-exceptions)
for a method that can throw. A nested fault retires the
edited owners and unwinds the caller even if the host reports success.

In C, use `vv_value_Image_loan_bind(loan, &image)` for the original owner.
For a field, declare a local `vv_owned_Image temp` and pass
`vv_value_Image_loan_open(loan, &temp)` to the nested call. Check for a
null handle. Pair each successful open with
`vv_value_Image_loan_close(loan, &temp)` on every exit. Never retain or
dispose the temporary, or access the original during the visit.

The [image example](../tests/integration/packages/queue/image.vive)
edits both images in a spread. Its [C++ client](../tests/integration/packages/queue/client.cc)
reenters the method using both forms.

### Transfer a store to a host method

Use `take` when a buffer made in Vive must outlive the call. End
any loans of the buffer first. The host can keep the allocation
without copying its elements or supplying an owner up front.

```vive
pub interface ImagePublisher<Pixel>
  fn publish(self:&Self, take data:buffer<Pixel>)
pub dynamic ImagePort = ImagePublisher<u32>

fn make_frame(count:word) -> pixels:buffer<u32>
  black := u32(0)
  buffer.repeat pixels count black ?

pub fn send(port:&ImagePort, count:word)
  port.publish(make_frame(count)?)?
```

The inner call must succeed before `publish` runs. If you already
hold the buffer in a local, pass `port.publish(move pixels)?`.
With `VIVE_CPP_SPANS`, let the C++ receiver accept the owner by value.

```cpp
struct Album {
    vive::buffer<uint32_t>& image;

    bool publish(vive::buffer<uint32_t> data) const noexcept {
        if (data.empty()) return false;
        image = std::move(data);
        return true;
    }
};
vive::buffer<uint32_t> image;
Album album{image};
auto port = vive::borrowed::callback<vv_obj_ImagePort>(album);
```

Here a refusal destroys `data` and leaves `image` alone. Once the
method is entered, Vive gives up the input on both exits. Moving it
into the host and then returning `false` keeps it in the host. A
failure before the call leaves a named argument with the caller.

Use the generated opaque owner for a private or restricted buffer
element. A slot store transfers as `vive::slot_state`. The transferred
owner can enter another export of the same package. Keep the library
loaded through its last disposal. The [queue client](../tests/integration/packages/queue/client.cc)
calls an export from inside `publish` and checks that the returned
slice still points at the original allocation.

### Transfer a mobile value to a host method

A host method can take a private record, variant or fixed array that
qualifies as a move-only owner. The [print example](../tests/integration/packages/queue/image.vive)
uses an image buffer and a ticket with a C disposer.

```vive
pub interface PrintShop
  fn submit(self:&Self, page:word, take job:Print)
pub dynamic Printer = PrintShop
```

If the caller has an `on fail drop(job)` handler, finish preparing
all fallible arguments while it is active. Once the handoff is ready,
the refusal handler must settle only the owners still held by the
caller. When `job` is the last one, use the following sequence.

```vive
on fail fail
printer.submit(page, move job)?
```

Publish success-only outputs after this call returns successfully.

With `VIVE_CPP_SPANS`, accept the typed owner by value.

```cpp
vv_val_Print saved;
auto submit = [&](uint64_t page, vv_val_Print job) noexcept {
    if (!page) return false;
    saved = std::move(job);
    return true;
};
auto port = vive::borrowed::callback<vv_obj_Printer>(submit);
```

The same transfer rules apply as for buffers. The parameter releases
the job on either return unless you move it elsewhere. If the callback can throw, use a
[host call scope](../tests/integration/open_interface/README.md#preserve-host-exceptions).
You can pass the owner to other entries of the
same package. Keep the library loaded until the last owner is released.

In C, `vv_take_Print` contains a borrowed address `store` and
the package’s `drop` function. Before returning, dispose with
`arg.drop(arg.store)` or move the value into a vacant owner with
`vv_owned_Print job = {*arg.store, arg.drop};`. Only the new owner
may retain the value. The original address expires when the method returns.
Both carrier names are available even if the method is the only host
entry that mentions `Print`.

### Return an owner from a host method

Return a mobile record, variant, fixed array, buffer or slot store
from the method. The caller receives a fresh owner on success.
It can use or move that owner without holding a loan on the receiver.

```vive
pub interface PrintDesk
  fn next(self:&Self, edit image:Image) -> job:Print
pub dynamic Desk = PrintDesk

pub fn collect_print(desk:&Desk, edit image:Image) -> n:word
  using job := desk.next(edit image)?
  return job.ticket.id
```

[The client](../tests/integration/packages/queue/client.cc) returns the
job it kept from `submit`. A C++20 method can return `vv_val_Print`
directly, or use `std::optional<vv_val_Print>` to refuse.
To keep the result type in the Vive declaration, use the
[generated method alias](../tests/integration/open_interface/README.md#name-the-result-of-a-host-method).

```cpp
using Reply = vive::returns<vv_obj_Desk>;
auto next = [&](vv_value_Image_loan*) noexcept -> Reply::call_next { return std::move(saved); };
auto desk = vive::borrowed::callback<vv_obj_Desk>(next);
```

Use a pair or tuple for several results. Vive checks that every owner
is live and has the expected package disposer before it publishes any
result. A moved-from owner refuses. A nested fault takes precedence
over the return status.

A C host receives a pointer to a vacant result. Move a live carrier
from the same package into it and clear the source. Never read the
payload of a vacant result or keep an alias to the transferred value.

| Result | C output | C++ return |
| --- | --- | --- |
| `Print` | `vv_owned_Print *` | `vv_val_Print` |
| `buffer<u32>` | `vv_buffer_result_u32 *`, fill `state` | `vive::buffer<uint32_t>` |
| `slots<Print>` | `vv_slot_state *` | `vive::slot_state` |

A table that takes and returns `Print` declares `vv_owned_Print`
and its C++ aliases once for all methods.

If the method forwards to a package constructor, it can also write
directly into the C output. This avoids an intermediate move of the
record's inline fields. For a method returning an `Image` use

```cpp
auto make = [](vv_owned_Image *out) noexcept { return vive_new_image(out); };
```

Moving a buffer copies the descriptor and keeps the allocation in place.
A large fixed array inside a record moves with the record. Use an edit
when the same owner should stay in place throughout the method.

Vive takes custody of every output the host fills, including on refusal.
If any result fails admission, the method refuses, or a nested edit
faults, Vive releases the staged owners in reverse order through their
own disposers. The host must supply a valid disposer for every live
value and keep each defining library loaded until disposal.

### Reenter a store from a host method

An open method can [lend a store, buffer or slice](../tests/integration/open_interface/README.md#borrow-from-the-receiver)
from its receiver. The package compiles a store lender with the
entries that own the same resident type so they agree on the handle's
disposer. Packed callers keep their native code. The eventual consumer
links the table adapter with its own entries.

An open method can edit a buffer or slot store. In C, bind its
loan to the original owner with `vv_buffer_loan_bind` or
`vv_slot_loan_bind`. Pass the returned handle to nested calls.
It has the same address as the owner and comes from the active
borrow. A different owner fails to bind.

For a typed C++ buffer, give the callback the loan and the owner.
The following callback can grow the buffer. After the outer call
returns, `rows.span()` refers to its current elements.

```cpp
namespace v = vive::borrowed;
vive::buffer<uint32_t> rows;
auto paint = [&](vv_buffer_loan *loan, uint64_t count) noexcept {
    return v::with_loan(rows, loan, [&](auto dest) {
        return v::vive_grow_image(dest, count);
    });
};
```

Pass `dest` to nested calls in this scope. It retains the buffer’s
element type. Read-only calls accept it too. Obtain any spans again
after a call that can grow the buffer.

For calls through C pointers, keep a `vive::reentrant_slot_state` or
`vive::reentrant_buffer_state` in the host. The owner stays at one
address. To bind the same store across several methods in C++20, name
it once when you bind the interface.

```cpp
namespace v = vive::borrowed;
v::host_calls calls{receiver};
auto queue = v::on_loan<uint64_t>([](auto& host) noexcept -> auto& { return host.queue; });
auto visitor = calls.bind<vv_obj_Visits>(queue);
```

In the [queue example](../tests/integration/packages/queue/lib.vive),
the method starts with a count and two editable stores. The host can
read the count from the queue. It explicitly omits the leading
`uint64_t` and uses the first loan for `host.queue`. The host method
receives the **second** loan and the request span. A loan for a
different queue refuses before calling the method.

Use `v::on_loan(selector)` when the loan comes first. The selector
must be stateless and `noexcept` and return the store by reference.
If you specify prefix types, the adapter also accepts them immediately
before the loan. It consumes only an exact match and passes methods
without either form their ordinary arguments. Use this only for
context that the host already has. A non-throwing receiver can use
`v::callback<Port>(receiver, queue)` instead.

To select a store from the arguments or inspect the context yourself,
keep the loan parameter and bind it inside the method.

```cpp
return host.queue.with_loan(loan, [&] { return host.deliver(message); });
```

Methods reached through `deliver` can keep calling `host.queue.get()`.
A method can borrow independent inputs alongside the store. A
`slice<Request>` parameter, for example, reaches the C or C++ callback
as `const vv_obj_Request *` and an element count. The pointer refers
to the original slice and is valid for the duration of the call.

Nested callbacks restore the enclosing loan when they return. Close all
resident loans before forwarding the store, and keep it alive without
resetting it until the callback returns. A [host call scope](../tests/integration/open_interface/README.md#preserve-host-exceptions)
can catch exceptions and rethrow them after the loans end. [Method signature](../tests/integration/packages/queue/lib.vive)
· [Host implementation](../tests/integration/packages/queue/client.cc)

If calls can finish out of order, keep the store in a `vive::slot_state`
and lock it for each complete operation. Before unlocking to call
external code, finish the operation and copy or pin the selected data
in the caller. A callback may replace an entry as soon as the lock
is released. Recheck the entry under the lock before publishing.
An editable loan must end before you unlock.

### Link independent clients of a static archive

Exports that share a handle type also share a disposer and an object
file. This includes shared references. An export that accepts two
handle types connects their groups. When one client links a member
of a group, it can also pull in another member's callback symbols.

For independent stores with different providers, give each resident
record its own nominal type. If each client is an ELF shared library
and keeps the Vive symbols private, another option is to compile the
archive with `-fPIC -ffunction-sections -fdata-sections`. Link each
client with `-Wl,--exclude-libs,libexample.a -Wl,--gc-sections` using
the archive's filename. This lets the linker discard unused wrappers
and hides the archive's symbols from other libraries.

### Forward a store from an inline entry

When an inline entry calls a helper that changes a store, Vive
compiles that helper into the library. You can keep it private.
The [queue client](../tests/integration/packages/queue/notes.vive)
reads a value and then removes it.

<!-- vive:check -->
```vive
fn consume_note(edit notes:slots<word>)
  slots.take notes 0 item ?

pub fn take_note(edit notes:slots<word>) -> out:word
  note := notes[0]
  consume_note(edit notes)?
  return note
```

```toml
[exports]
take_note = "vive_take_note"

[native]
inline = ["vive_take_note"]
```

Vive follows calls from the inline entry to the first helper that
needs to own or update storage. When a helper edits a resident,
Vive keeps the indexed edit and its private loans inside that helper.
The worker uses the same local imports as an explicitly selected one,
including on an incremental rebuild. An explicit `local = ["lib.vive#queue_length"]`
can keep a larger operation, including a read-only one, in the
library. The [queue](../tests/integration/packages/queue/lib.vive)
uses this to keep its private layout out of the caller.

In the header, a `slots<T>` or `buffer<T>` parameter can be edited or shared
through `ref`. It must be live on both ordinary exits.
You can pass it to other procedures. An inline entry can also create a fresh
local store with literal capacity zero. For example, [`Image(..0)`](../tests/integration/packages/queue/image.vive)
creates an empty buffer in place. A local descriptor requires no element
declaration in the header. The [reference rule](../../proofs/lean/ViveProofs/Packages/HostRecipe.lean)
shows that empty initialization uses no allocation request. To grow
the store, pass it to a compiled helper.
Both forms support length, capacity,
occupancy and shared reads. To modify a resident, close any conflicting
loan and call a compiled worker. That worker must be callable
without a saved stack. A private allocation starts empty. In a host-only
build, explicit saves, incoming owners and precompiled workers that
carry saved words determine which other workers need to pass the stack.

Helpers may return a shared reference to a nested store. For example,
the [image client](../tests/integration/packages/queue/image.vive)
uses an inline entry to lend pixels without copying them.

```vive
fn plane(store:&slots<Image>, index:word) -> pixels:&buffer<u32>@store
  pixels = &store[index].pixels

pub fn project(store:&slots<Image>, first count:word) -> part:u32[]@store
  pixels := plane(store, 0)?
  slice.open part pixels first count ?
```

An inline entry can also lend an editable window into a buffer field.
In the same example, `paint_pixel` calls
`fill_pixel(edit image.pixels[index,1], color)?`. A valid index lets
the helper write to the original allocation. An invalid index refuses
before the write. The window ends on both exits.

Private records and inline arrays can contain buffers and other slot
stores. [`queue_capacity`](../tests/integration/packages/queue/lib.vive)
reads the capacity of a nested deque without exposing the layout of its
elements. A missing resident or invalid window refuses without publishing
a result. Keep the store alive and unchanged through the last use of
the result. An inline body can receive a new store from a worker
and pass it to another worker or a taking method. It can also borrow
from the local store and release it with `drop` or `using`, as in
[`WithScratch`](../std/README.md#borrow-temporary-rows).
The library supplies the same disposer for ordinary exits and faults.
Keep allocation and direct storage edits in compiled helpers.

Link the matching package library even if every call is inline. Its
read-only table supplies the compiled workers and the same disposer
addresses used by the ordinary exports. Even when `ready` is zero,
the call checks all arguments,
rejects failed or mismatched handles and binds empty editable ones.
Refusal preserves prior edits. A fault disposes the editable stores
and marks their handles failed. Rebuild callers when the header changes.

If the common case needs no store, consider a separate plain
predicate. Its caller can pass the handles to a second entry only
when needed. This changes when admission and binding occur. Compare
the cost of both paths with realistic inputs before combining them.

### Pass borrowed ranges from C++20

Define `VIVE_CPP_SPANS` before including the generated header and put
Vive’s runtime headers on the include path. Use `vive::borrowed` for
ordinary flat exports, including those without a range. When the C++
signature matches C, the name refers to the C function itself. Removing
a range parameter leaves the namespace and function name unchanged.
For example, the [queue client](../tests/integration/packages/queue/client.cc)
calls an export with mutable bytes, read-only bytes, a key and a result.

```cpp
#define VIVE_CPP_SPANS
#include "queue.h"
#include <string_view>

namespace v = vive::borrowed;
uint8_t dst[1];
vv_obj_Key key{};
uint64_t value;
bool ok = v::vive_copy_byte(dst, std::string_view{"abc"}, &key, &value);
```

Typed inputs accept `std::span<const T>` or, for mutable storage,
`std::span<T>`. Compatible arrays and vectors convert directly. Counts
are in elements. Read-only byte inputs also accept character ranges such
as `std::string_view` and `std::span<const char>`. The adapter passes the
whole range, including embedded zeros. Use `std::string_view` for text
without a terminating zero. For an octet pointer and length, pass
`{data, size}` with a `uint8_t*` or, for a read, `const uint8_t*`.

`v::bytes(range)` exposes the full object representation of a sized,
contiguous borrowed range of trivially copyable elements. It returns a
standard span of `const std::byte` for const elements and `std::byte`
for mutable elements. Pass an array, a vector lvalue or a span. Keep
the underlying storage alive and stationary while a call or returned
view retains it. Edits must leave every element with a valid representation.
A typed `std::span` can also use `std::as_bytes` or `std::as_writable_bytes`.

Keep the storage alive for the call. The adapter passes its address and
extent to the ordinary entry without copying or retaining the range.
The same checks, writes and refusal rules apply. Qualified calls follow
the header's inline selection. The C functions and call sites keep
their existing signatures.

If a result borrows from a range, pass a named owner or a view of
storage that outlives the result. For example, the
[queue client](../tests/integration/packages/queue/client.cc)
passes an array to a function returning `part:u8[]@src`.

```cpp
std::array<uint8_t, 4> row{4, 5, 6, 7};
auto suffix = v::get_if<v::vive_suffix>(row, 2);
```

The suffix begins at `row[2]`. Passing a temporary owning array
here is a compile error. Keep `row` alive and at the same address
until the last use of the suffix. You can also
[collect several results, including native floating-point values](#collect-results-in-c20).

### Reuse range checks across C++ calls

For repeated calls over the same storage, list the status exports in
the manifest.

```toml
[native]
call_sites = ["vive_append_pair"]
```

The [queue client](../tests/integration/packages/queue/client.cc)
calls the same worker through a C++17 object and the ordinary C function.

```cpp
vive::slot_state left, right, notes;
vive::call_site<&vive_append_pair> append;
uint64_t total;
bool ok = append(0, left.get(), 10, notes.get(), right.get(), &total);
```

When `VIVE_CPP_SPANS` is enabled, `vive::borrowed::call(site, …)` accepts
the same ranges as the corresponding direct adapter. For example, with
`vive::call_site<&vive_copy_byte> copy`, call
`vive::borrowed::call(copy, dst, input, &key, &value)`. Both forms reuse
the same site and its range checks.

Keep a call site with the instance that owns the inputs. Its private
storage records numeric addresses and counts. Each call checks that the
current ranges fit inside the last validated ones. A new address or a
larger count triggers full range validation, including separation from
the call site. A previously checked range can shrink to zero. A span
with a minimum length must still satisfy that minimum.

A wide signature can require hundreds of pairwise checks. The wrapper can
sort the writable address ranges once, check neighboring writers, then
search for a conflict with each read-only range. Only the temporary index
moves. This first check includes the binding frame, results and every
borrowed row. For word results with no borrowed inputs, the wrapper
can check aligned destinations by address and fall back to interval
sorting for partial overlaps. The worker still publishes each value
through its original pointer. Small signatures compare ranges directly. See the
[separation proof](../Vive/Core/ByteRanges/Sorted.lean) and
[binding cost study](../../benchmarks/studies/core/compiler_exports/README.md#host-binding-costs).

If a fixed-size input object and a variable-length input range must
be disjoint, the entry tells GCC to expect the host checks to pass.
Otherwise the combined branch estimates can discourage vectorization
of the worker. Every check still runs in its original order, and a
failed check still returns before the worker runs. The hint says
nothing about refusals inside the worker.

Input values, handle types and faults are checked on every call.
The caller supplies live storage for each invocation and can release
it between calls. Use a separate call site for concurrent invocations.
The object requires no allocation. Its first use after relocation runs
the full checks again.

This option supports flat views, C objects and persistent stores.
Copied owners, nested host views and arrays of byte descriptors use the
ordinary API. Measure both forms when addresses change frequently.

### Reuse range checks in C

For each `call_sites` export, the header declares a `struct vv_ranges_<symbol>`
and `vv_site_<symbol>`. Pass the address of a zero-initialized site followed by
the ordinary entry's arguments. The site tracks numeric ranges, so the caller
can end each borrow after the call. Its next call validates a new address or
a growing range. The site itself participates in the separation checks.
Use an independent site for each concurrent caller.

```c
struct vv_ranges_vive_copy_byte site = {0};
uint8_t dst[2], src[] = {41, 43};
vv_obj_Key key = {1};
uint64_t value;
bool ok = vv_site_vive_copy_byte(&site, dst, 2, src, 2, &key, &value);
```

### Bind stable storage once

If you control the storage lifetime and the addresses and lengths stay
fixed for many calls, you can leave them out of the repeated invocation.
You can bind the same status exports as a call site, and also bind
an export taking a [list of byte regions](#borrow-several-byte-regions).

```toml
[native]
bound_calls = ["vive_append_pair"]
```

```cpp
vive::slot_state left, right, notes;
uint64_t total;
vive::bound_call<&vive_append_pair> append;
if (!append.bind(left.get(), notes.get(), right.get(), &total)) return false;
bool ok = append(0, 10);
```

The C header exposes a corresponding `struct vv_bound_<symbol>`. Initialize
it to zero, bind the retained addresses and invoke it with the remaining
arguments. `vv_run_<symbol>` accepts the frame through a `const void *`
context so it can serve as a callback with the matching signature.
Keep the frame at its bound address. A failed bind clears the binding.
Treat all site and frame fields as compiler-managed.
See the [C queue client](../tests/integration/packages/queue/frames.c).

```c
struct vv_bound_vive_copy_byte frame = {0};
if (!vv_bind_vive_copy_byte(&frame, dst, 2, src, 2, &key, &value)) return false;
bool ok = vv_run_vive_copy_byte(&frame);
```

The inline `vv_call_bound_<symbol>` takes the frame and the complete ordinary
argument list. It binds on first use and again after a change to the frame
address, an input or output address, or a count. The retained addresses
must stay live until a rebind or reset. Start with a fresh zeroed frame
when a retained loan ends or a descriptor table changes in place.

For an export with [reborrowed inputs](#pass-a-fresh-loan-to-a-bound-worker),
`vv_call_retained_<symbol>` takes the same arguments. After binding, it
compares only the frame and the input identities listed in `native.reborrow`.
Each call supplies those inputs afresh. **Keep every other pointer and extent
fixed** through the binding's lifetime. Each call reads the current by-value
arguments. Use independent frames for concurrent callers.

Read the C signature in two passes. Give `bind` every pointer, including
output addresses, and each range's element count. Pass the remaining
by-value inputs to `operator()`. Preserve the original order in each
group. With `VIVE_CPP_SPANS`, you can pass ranges directly, as in
`vive::borrowed::bind(copy, dst, input, &key, &value)` followed by
`copy()`. See the [queue client](../tests/integration/packages/queue/client.cc).

**Keep every retained address and extent valid.** Binding checks ranges,
including alignment, minimum lengths and separation from the frame.
It stores the pointers and range descriptors without allocating or
copying the data. Each call reads current data, checks input values and
handle state, and uses the ordinary worker and publication rules.

When a separate source worker handles the call, the host can pass it
the bound frame and the current by-value inputs. The worker reads
borrowed addresses from the frame. The host checks every handle before
installing any missing disposer. Repeating a valid binding requires no
disposer writes. Prebuilt workers use their published ABI.

A thread-safe foreign call can require cancellation protection even
several calls below the entry. The linker follows disposal adapters through
compiled objects and archives. If a threaded disposer can interrupt
an enclosing control scope or a release marked `clobbers_fp`, the
entry uses its external wrapper even for direct calls. The executor
disables cancellation before invoking the worker and restores the
caller's state after cleanup and publication. Repeated calls inside this scope can reuse a
prepared frame. Restoring an enabled state can deliver a pending
cancellation. On systems that unwind the C++ stack to deliver it, the
caller's frames must allow unwinding. The generated call-site and
bound call operators omit `noexcept` for these protected entries.
When a callback invokes a protected entry, keep cancellation disabled
across the outer call so it cannot unwind the callback.
See the [scoped callback test](../tests/integration/packages/masked.cc).

Call `reset()` before releasing or resizing the storage and bind again
before the next call. The frame cannot detect a moved or resized buffer.
It refuses calls after a failed bind, after a reset, or at a different
address. Give each concurrent invocation its own frame and exclusive
access to its writable storage. If the ranges change often, use
`call_site` for flat inputs or the ordinary entry.

To let Vive select and invoke a set of these frames, expose a
[single-method interface](../tests/integration/open_interface/README.md#call-a-list-of-workers)
and borrow each bound call with `vive::borrowed::callback<Interface>`.
The method takes the remaining by-value arguments. A retained address
must stay disjoint from any live Vive loan that would conflict with its
use. To edit a place lent by the caller, pass the loan through the method.

When several workers share a lifetime, keep them as fields of one C++
object. Its [interface](../tests/integration/open_interface/README.md#borrow-several-workers-through-one-receiver)
can use those fields and ordinary host methods together. Each worker
keeps its own binding. There is only one receiver to lend.

For `slice<bytes>`, binding checks the entire descriptor table,
including rows the worker might skip. Keep the table, every descriptor
and the storage it describes valid until reset. You can edit the bytes
between calls. Before replacing a row or resizing its storage, reset
the frame and bind again after the change. See the [segment client](../tests/integration/packages/native_exports.py).

### Pass a fresh loan to a bound worker

Use `native.reborrow` when a method lends an object or range to a
worker at each call. The [queue example](../tests/integration/packages/queue/lib.vive)
shares the signature between the method and its worker.

```vive
signature Update(edit dst:Request, offset:word, src:Request[])
pub interface Writer
  fn put(self:&Self, ..Update)
pub dynamic Sink = Writer

pub fn put(..Update, key:&Key)
  dst.mode = src[offset].mode + word(key.index)
```

```toml
[native.reborrow]
vive_put = ["dst", "src"]
```

List the public names of the borrowed inputs to supply on each call.
Scalars such as `offset` already pass by value on every call.
This declaration also enables the bound call.
Bind all storage to check separation. The frame saves only the numeric
address and any element count for each listed input.

```cpp
namespace v = vive::borrowed;
vive::bound_call<&vive_put> put;
if (!v::bind(put, &dst, src, &key)) return false;
const auto sink = v::callback<vv_obj_Sink>(put);
return v::vive_forward(&sink, &dst, 1, src);
```

Here the frame retains `key`. When Vive calls `sink.put`, the worker
receives the current `dst`, `offset` and `src` in declaration order.
The method table calls the bound entry directly when the signatures
match. From C++, invoke the same worker with `v::call(put, &dst, 1, src)`.
A different address or count returns `false` before the worker runs.
To rebind automatically when a listed input changes, use `v::call_bound`
and supply all the arguments, including `&key`.

In a release build, a local worker with fresh loans can share one execution
body across ordinary, call-site and bound calls. If the worker has its own
object and only one host export, the first two paths run their usual checks
and construct a temporary frame. The bound path uses the saved frame.
Another source caller, a second export or an explicit `native.separate`
entry keeps the worker's independent entry point. Inline headers, archives
and cancellation scopes are unchanged.

Use flat borrowed inputs. A `slice<bytes>` contains further addresses,
and an [editable store callback](#reenter-a-store-from-a-host-method)
receives a loan token that a host method must first bind to its owner.
A [mobile record edit](#edit-a-mobile-record-from-a-host-method)
uses a scoped visit.
An edit of a `mutview` element lends a temporary. To lend the original
object, pass a one-element range to the method.

```vive
pub interface Copier
  fn copy_row(self:&Self, edit dst:mutview<Request>, src:Request[])
pub dynamic CopyRows = Copier

pub fn copy_row(edit dst:Request, src:&Request)
  dst.mode = src.mode

pub fn forward_rows(rows:&CopyRows, edit dst:mutview<Request>, src:Request[], index:word)
  rows.copy_row(edit dst[index,1], src[index,1])?
```

List both `dst` and `src` under `vive_copy_row` in `native.reborrow`.
Bind the addresses of the two selected objects, then expose the frame with
`v::callback<vv_obj_CopyRows>(copy)`. Each method input can lend
one object this way. The element type and read or edit access must
match. The adapter refuses a count other than one before passing
the current pointers to the bound entry for its address checks. Other
ranges and values pass through in order. The selected storage must
hold live objects of the declared C type for the duration of the call.
The worker edits that storage in place, with no row snapshot or writeback.
Keep the frame still and alive while the method table borrows it.

### Watch the arguments that can change

When most addresses are stable, `vive::borrowed::call_bound` can do
both steps. Pass the original arguments in order. Wrap each pointer or
range that can change in `watch` unless it already uses `reborrow`.
The first call binds every address.
A change in a watched address or count binds the current arguments.
If the writable ranges stay fixed, a new reader only needs checking
against those ranges. The binder can reuse the other checks without
keeping another copy of the arguments. When the address and count
match, `watch` still uses the saved pointer. Reset the frame when
a retained loan ends, even if the next loan starts at the same address.
For retained ranges, `bind` and `call_bound` accept named containers
and borrowed views. Keep their backing storage alive. A failed bind
invalidates the previous binding and returns `false` without running
the worker.

```cpp
namespace v = vive::borrowed;
vive::bound_call<&vive_copy_byte> copy;
uint64_t value;
for (auto input : packets) {
    if (!v::call_bound(copy, dst, v::watch(input), &key, &value)) return false;
}
```

Here `packets` supplies live spans. **Every unmarked pointer and range
must remain fixed** while the frame is bound. Payloads may change.
For a descriptor table, `watch` sees only its address and row count.
Reset before changing a descriptor in place.
Pass a fixed container directly. The adapter reads its address and size
only when binding. C++ still evaluates argument expressions on each call.
Each invocation reads the new by-value arguments. Use this C++20 adapter
with `VIVE_CPP_SPANS`. Reset the frame before switching which arguments
you watch or ending the lifetime of the fixed storage.

Lean proves [why shrinking ranges preserves separation](../Vive/Core/ByteRanges/AddressWord.lean)
and [where the entry or its separate executor protects the worker call](../../proofs/lean/ViveProofs/Protocols/Native/Package.lean)
when the worker requires a cancellation scope. These proofs assume
live host storage and correct execution by the native toolchain.

## Compare standard library releases

Use a clean checkout of each release so the compiler and the standard
library come from the same revision. From the candidate checkout, set
`previous` to the path of the preceding 1.x release and run

```sh
reports=$(mktemp -d)
(cd "$previous" && ./dev build packageCore && python3 scripts/std_contract.py > "$reports/previous.jsonl") &&
./dev build packageCore &&
python3 scripts/std_contract.py > "$reports/current.jsonl" &&
diff -u "$reports/previous.jsonl" "$reports/current.jsonl"
```

The [release query](../../scripts/std_contract.py) admits each standard
module as the sole selection in `std.modules`. It records the public
declarations available through that selection, including defaults, ordered
fields and exits, loan origins, generic requirements, method bindings,
effects, provider trust, static rows and template parameters. A `module`
line records each selector. Public declarations have a kind and a name.

On each procedure and binding target, `defaultFP` reports whether the
worker needs default floating-point controls and `clobbersFP` whether
it can change them. `parallel` reports whether it reaches a parallel
region or a thread-safe foreign call. Check all three when reviewing
[ambient callbacks](#use-the-callers-floating-point-rounding-mode).
A new parallel region can affect callers even if the old worker already
declared `!{spawn}`. For a captured loan, check that its zero-based
input position still appears in `retained` on the selected worker.

A re-export appears under the name callers import. Type and template
facts retain their checked identities. Redirecting an alias to a different
domain is visible even when its range stays the same. An alias reports its
checked target in `resolved`. A declaration family reports captured `roles`
when its file supplies a default type or names with declared types.
Each named role records its input type, edit permission, any field selection
and the type available to body locals, if any. For example, changing
`places: u16` to `places: u32` widens an unannotated logical input.
When a caller supplies the declaration keyword, check whether any
of the resulting headings uses that default. An input can also
supply the setting itself. For `{kind}: Row<Lane>` with `kind` set
to `places`, a change to the private `Lane` can widen a generated input.
A template’s `constants` records scalar code reads in defaults, typed
inputs and generated code columns. It also records the choices in a
statement such as `out = Rates::{key}.cost`. Removing a selectable
member breaks callers that supply its name. For `Prices::{field}[i]`,
check `columnTypes` for the result type of each selectable column
under its qualified name. If `book` defaults to `Prices`, a read of
`book::cost[i]` includes `Prices::cost` in that map. For a byte or
floating-point cell such as `Names::{key}.label`, the name also
identifies the member. If a caller supplies `Item.data` to
`Prices::{field}[i]`, the index selects a byte within that cell.
Renaming `Item` changes the `Prices::Item.data` entry.
In `word(Prices::Item {suffix})`, the caller can supply `.rank`.
Check `Prices::Item.rank` even when `{suffix}` selects a protected
`` syntax `suffix` `` input.
The same entry applies if a helper takes `.` and `rank` separately.
Inside ``static for `suffix` in [Item]``, the selector
``Prices::{`suffix`}.{suffix}`` can take its member from the row
and the field `rank` from the caller’s syntax input.
If an argument ends in `Prices::Item.`, the next operand can
complete the field. This prefix does not read the ordinal of `Item`.
For `word(Prices::rank {suffix})` and `[0]`, look for the indexed
column `Prices::rank` in `columnTypes`.
If a helper has `syntax book=Prices::Item` and reads
`word({book} {suffix})`, the default still names the helper’s
`Prices`. A required `suffix` forwarded with `..` can select
`.rank` or, when `Item` also names a column, `[0]`. Check the
amount of `Prices::Item.rank` and the type of the indexed column
`Prices::Item` in the helper expansion.
A buyer’s own `Prices` cannot replace the helper’s omitted default.
An open member can also select `*.len`. Adding a row changes
`Prices::*.len` in `constants`.
A caller can pass `fee[0]` to `word(Prices::{key})` to index
the file’s `Prices` table. Suppose a family emits a code catalog
named `Prices` with a `fee` column. Passing `fee` to
`Prices::Item.{field}` uses `Item` as the row index into that table.
Look for `Prices::fee` in `columnTypes` for either read. When the
heading and read reuse an input, the same value must fit both.
For example, if `Price_A` declares only `Item_A`, reading
`Price_A::Item_{key}.fee_{key}` selects `fee_A`.
If the caller supplies `Item.rank+%Buyer::fee`, the index applies to
`Buyer::fee`. Check the provider's `Prices::Item.rank` in `constants`.
Under a supplied header, `{Book}::{Kind}[i]` selects a column
by its catalog and field. Renaming a row leaves that indexed read
intact. For `{Book}::{Kind}[word(Offset::{Book})]`, also
check the offset selected from `Offset` under `constants`.
One row can supply the helper’s `Low::High` and another the
caller’s identically named field. In `columnTypes`, look for
`Low::High` and `Book=Low::High` when `Book` supplies the second
catalog. The approval covers both result types. Passing the catalog
and member through separate inner lists preserves their original rows.
Two fragments can each capture a `static key` using `nameof` and
pass both names to a helper in one list. If both names complete
`Low3::Value[0]`, each selects the table in the module that captured
it. Check both types under the helper’s `columnTypes`, even when
the labels or the two types are equal.
Indexing a flat table with `Price_{key}[i]` records the type under
each selectable table name. For iteration over `Price_{key}.rows[i]`,
check `rowTypes` for an entry such as `Price_A.rows`.
The same entry applies when syntax inputs supply `for` or `rows`.
Removing the offsets removes that entry. A worker place can
hide a table with the same name. If a fragment binds a local record `T`
and passes `T.rows` to a helper's syntax input, the helper iterates
over the record field. This read makes no promise about the private table `T`.
If the fragment omits that input and the helper defaults to its own
`T.rows` table, check the expansion's `rowTypes`. An explicit `Name::field[i]`
can still select a table column. If the family generates that
column, check the table declaration in `patterns`.
A default such as `amount:word=Prices::fee[0]` also records
`Prices::fee` in `columnTypes`. Changing the type of the column
can break a caller that omits `amount`. The index selects a row
by position, so renaming a member called `fee` leaves this read intact.
With `syntax cell=Prices::fee`, a read of `cell[i]` records the
column type. If a helper indexes the supplied selector, look in
its expansion row. In another file the helper uses its own input
name as the key. For example, `item::fee` describes the caller’s
column if the helper reads `item[i]`. The bare default also
contributes to `constants` if `Prices` has a member named `fee`.
If an imported helper declares `syntax item, n:word=item`, passing
`Prices[i]` as `item` supplies the indexed default for `n`. Check
`item` under that expansion’s `columnTypes`. Passing `n` explicitly
leaves this default unused.
Suppose a fragment declares `syntax rows=left` and passes
`` [({rows},`rows`)] `` inside `static for rows in [right]`.
A caller can pass `` `left` `` from `` static for {`left`} in [left] ``.
The pair then supplies `left` and `rows`.
If the helper binds the pair as `k,v` and defaults to
`word(Cost_{k}_{v}[0])`, check `Cost_left_rows` in `columnTypes`.
If a further helper receives `Cost_{k}_{v}` as `name`, the default
`word(name[0])` reads the same table. Changing its result from
`word` to `f64` changes the approval. Changing a table value
while keeping that result type does not.
The same default counts inside `static if flag == 1` when a
caller can supply `1`, even if `flag` defaults to `0`. If the
helper always receives `0`, that arm does not read the table.
An open condition does not change how many columns an offered
tuple must bind. For a fixed pair `(Pick,Spare)`, renaming both
fields can select either member, leaving `Other` private.
If `syntax field=fee[0]` completes `Prices::{field}`, check both
`columnTypes` and `constants`. The default selects a column and
a caller can still pass a scalar member.
If your call passes only a catalog to a helper that reads
`book::{field}` with `syntax field=fee[0]`, the expansion records
`book::fee`. That read leaves other columns private.
If the completed operand selects the same column, the expansion
keeps the written slot. When another module supplies its own
`Rates::fee[0]` to the helper, look for a separate entry for that
column even if both have the same type.
Selections of different named members also keep distinct entries.
A default such as `syntax list=T.rows` can supply an offset row
for iteration over `list[0]`. If an import also supplies a flat
table called `T.rows`, check `columnTypes` for its scalar type.
Removing the offsets breaks the `rowTypes` promise even when the
flat table supplies the same type.
If the caller chooses `take` in `expand take(out, list)`,
look for both types in that expansion. The caller's fragment
can supply the index and use `list[0]` in either role.
If you pass the whole `Prices` catalog to `take`, the caller can
choose a named column. For a code family, also check `constants`
for choices such as `Prices::Low.fee` and `Prices::*.len`.
A draft pin can show one row for two nested helpers if their reports
were identical. When only one helper indexes the column, the reports
now differ. Compare both expansion rows before updating that pin.

Adding a private code to `Sizes`
changes the array accepted by `data:word[Sizes::*.len]`. When a family
declares `columns cost:u8<Price>` and the caller supplies the member,
the report includes each price the caller can select. When inputs
supply catalog options, a positional cell can fall in different
columns. Check `constants` for the members each layout reads. The file
that wrote `Price` supplies the catalog, unless this instance declares it.
To use a catalog from the caller, make its name a template parameter.
For example, if you pass `Index` as `book` to a family that emits the
row `First {book}::A`, a loop over the generated rows and an indexed
read of that column both use your `Index::A`. Omitting `book=Index`
uses the family’s own `Index` for both reads.
If `shade` defaults to `R`, a caller can still select `Tint_B` for
`data:u8[Tint_{shade}::Color]`. Changing `Tint_B::Color` changes the
array size and the report. Look under `collections` for the rows
of each matching code family or table in a loop over `Tint_{shade}`.
For `Tint_{shade}(..)`, the entries list record fields in declaration
order, even if a template input supplies the loop’s `in`.
A declaration with `..Tint_{shade}:u8` lists
the selected labels under `fieldGroups`. Reordering those labels
changes which field a positional argument initializes.
In a declaration family with `Keys=Alt`, the size in
`` data:u8[`Keys`::Count] `` still comes from the private `Keys`.
The same rule holds for `` u8<`Keys`> ``, `` ..`Keys`:u8 `` and
`` (..`Keys`.text) ``. The report preserves each literal selection
when other parts of the declaration use interpolation.
The family or contributing fragment reports selected byte literals
under `byteSplices`. Changing a private cell used in `(Ink::Start.text)`
can duplicate another generated lookup key even if its length stays
the same. Equivalent spellings of the same bytes give the same value.
A public fragment that can supply catalog members reports its row
patterns and selections even if the caller declares the columns.
For example, renaming a member in that fragment changes the report
because a client can refer to the old name in its generated catalog.
When a generated header or closure names a signature, the template’s
`signatures` lists its resolved shape in order of use. For example,
changing the default in a private `signature Args(n:word=3)` changes
the report for a family that declares `fn name(..Args):word => n`.
If a fragment passes `Args` or a heading such as `fn(..Args):word`
to a helper, the report follows the signature in the supplying file.
For a stored closure such as `using f:Read<T> := fn => x`, check
`methods` for the interface’s method and the type inventory for `T`.
A declaration family’s `headers` lists worker headings and signatures the reader
can resolve with parameter names as placeholders. For example,
removing the default in `pub fn {name}(n:word=3):word` changes that
header and breaks a call to `calc()` after `instantiate Build calc`.
Review a generated input group such as `..Args` even if the family
has no worker. Removing `=3` from `signature Args(n:word=3)`
can break a call to the client’s own `fn read(..Args):word => n`.
Check `frame` for a named state in the entry and exit masks and
the family’s `constants` for a code used in an array dimension.
`data` shows the family’s direct type and code declarations that are
readable before instantiation. For example, removing `=300` in
`pub record {name} n:word=300 derive copy forget` changes that entry
and breaks `Cell()` after `instantiate Build Cell`. Check
`referencedTypes` for private field types and alias targets.
For a readable field such as `key:Tag<u8>` with `type Tag<I> = word`,
`fieldTypes` retains the type argument. Changing `u8` can change
a caller's specialization and invalidate the reviewed type.
Check `selections` for declarations inside namespaces and static blocks.
A heading named `read` in `namespace scale` gives `scale_read`.
Review its input types after local `places` defaults and any
`arithmetic` that differs from the family policy. A loop
such as `static for suffix in Keys` shows the `rows` of a known
collection and the heading pattern, such as `{name}{suffix}`.
Removing `A` from a private `Keys` changes these rows and can break
an existing call to `calcA` after `instantiate Build calc`.
Read catalog cells and loop selectors in declaration order. If the
family emits `codes Keys = B`, a later `static for key in Keys` selects
`B`. An earlier column can still read the file’s private `Keys`.
For `expand Row(..source.text)`, check the column at that call site.
Worker and record sizes can use a later catalog from the same call.
If a loop always supplies that catalog, its size contributes through
the generated declarations. The file’s shadowed size drops out of
`constants`.
If a branch or input decides whether the family supplies `Keys`,
check the members selected through either source. The loop can read
one private price for `A` and another for `B`. If the family accepts
`source=Keys`, the caller can replace it even when an outer loop
passes `source` to the inner loop.
The report expands shared member types and numbers code labels.
For fixed field names, `x y:word` and `x:word y:word` are equivalent.
If `x` is a template parameter, its own colon makes the label literal.
Write `{x}:word` to substitute it. Check `patterns` alongside the
resolved shape for generated labels such as `{x}_size`.
For a row `Left First` bound to `Book label`, the size in
`word[Book::{label}]` contributes `Left::First` to `constants`.
Writing `word[Book::label]` instead selects the literal member `label`.
If `label` is a family parameter, review the other members too.
For example, `label=Second` still lets a caller select `First`.
`constants` includes both sizes even when the catalog is private or
the worker inherits the type from `places` or an earlier signature.
For a size of `` `Keys`::Start.`mask` ``, look up that spelling in
`constants`. The worker uses the declared `mask` column in `Keys`
even if a family input named `Keys` defaults to another catalog.
If `property` can select `len` in `u8[Tint_{shade}::*.{property}]`,
compare the counts under `Tint_R::*.len`, `Tint_B::*.len` and the other
matching catalogs. Adding a label changes the array size.
The same count appears for `Book::{member}.len` when the input can
supply `*`. Changing a tag without changing the number of members
leaves this count unchanged. The same open input can also supply
`Color+Spare::*`. That makes the size `Book::Color+Spare::*.len`.
If `Spare` has one member and `Color` changes from 4 to 5, the array
grows from five elements to six. Check `Book::Color` in `constants`.
An `asm fn` heading shows the roles a caller passes to the leaf.
If it uses `static if` to select clauses or instructions, check
`selections` and the `bindings`, rows and `constants` that supply
each guard. For a called `asm fragment` with a guard, look under
`expansions` in the selection that calls it. A code value used in
a guard or range bound can leave a worker without any instructions.
For `expand Emit_{row} n`, follow `target` and the selected row to
see which helper the caller can choose. The names in each clause
refer to the inputs and local words in scope there.
A heading bound to Core instructions keeps its source result labels,
including anonymous results.
A declaration that still needs caller syntax appears in `patterns`.
For example, a caller-supplied `x:word=initial` leaves the adjacent
`y:word=1` visible for review. The pattern has no checked frame.
Check `patterns` for the operations a family binds. Removing
`bind EmptyValue<Item> EmptyValue_{Item}` keeps the generated worker
but leaves a client of `EmptyValue<Count>` without an implementation.
For a numeric table, check its offset name, column types and rows.
A fragment can return from the procedure that expands it. Suppose
`Gate(n:word)` contains `if n != 0 return n`. Its `exits` list
includes `{"exit":"ok","operands":1}`, even when the parenthesized
predicate spans several lines. Adding a second operand
changes which result rows can use `Gate`. Changing `n` to `7`
leaves the count unchanged. An explicit `fail` uses `err`.
An arm such as `0 => return .(n)` reports
`{"exit":"ok","operands":1,"forward":"."}`. The dot constructs
a value of the caller’s result type. For `return .Paid(n)`,
`forward` is `.Paid`. Indenting the return gives the same exit.
Check `exits` even if the fragment supplies just the arms of the
caller’s match. If a syntax input supplies `=>` in `0 sep break`,
the arm needs an enclosing loop. It still needs one if an input
defaults to `while` and the caller supplies `match`.

In `return [static for a in [0 1] => a], 4`, the array counts as
one operand and `4` as a second. Changing the expression that
computes each element leaves the operand count unchanged.

If a syntax input can supply the transfer, `command` names that
input. A default such as `syntax test=if` helps the reviewer locate
the action. In `0 sep send n`, a caller can supply `=>` and `return`
even if the defaults are `+` and `if`. In
`dst +%= n / d handle send 3`, a caller can supply `or` and
`return`. Check the handler’s exit even for a field or indexed
destination.

A static loop column shadows a syntax input of the same name
inside the loop. When `static for op in [send]` copies an input,
look for the command `send` under that selection. If the caller
supplies all the rows of `static for op in actions`, the command
names the column `op`. Passing `op` to a helper leaves the
helper’s command input open. Check that helper’s `exits` in the
selection’s `expansions`. A transfer under `static if 0 == 1` adds
no required exit. With `static if live == 1`, a caller can
override the default `static live=0` to enable the arm.
If the invocation of a private helper omits `live` and fixes it
to zero, that call needs no exit from the disabled arm.

In `static for tag in actions`, `` expand Charge(dst,`tag`) ``
can pass the plain column `tag`. Suppose `Charge` calls that input
`choice` and defaults `fee:u8` to `F_{choice}::Price`.
Check `constants` on the expansion. Even with `syntax actions=[B]`,
a caller can pass `[A]`, so review both `F_A::Price` and
`F_B::Price`. A separate marked binder keeps its own role.

If a supplied test, separator or operand leaves the argument list
symbolic, check `pattern`. In `if try probe x y z`
with an indented body, the three names are call operands. A return
in that body still exits the caller. If inputs supply both keywords
and the target, the same row can also bind a worker. Review the
possible caller exits and worker splices for your arguments. A
selected target can shadow a procedure or an interface in the file.

A return inside `static {op} {i} in [1]` with `syntax op=for`
also exits the caller. For a composed command, check the exits
that match its fixed letters. For example, `if n == 0 ret{tail} 7`
can return one operand when the caller supplies `urn`. When inputs
supply the entire spelling, `command` shows the name as written,
such as `{head}{tail}`.

For example, with `syntax handle=or syntax send=return`,
`got := 1 / n handle send 9` reports `send` with one operand.
Even if `got` is private and unused, a refusal can return before
`..body`. The block’s `control` list keeps that step.

Look under `selections` for a conditional requirement and
`expansions` for one imposed by a helper. A `loop` entry for
`break` or `continue` means the caller supplies the loop.
A `body` of `loop` means a block passed to `..body`
can use the fragment’s loop. When the block is inside a worker,
check its heading and `in_loop`. Returns in that block finish the
worker. If a bare `fn` inherits its inputs and results, inspect
`methods` for its full signature. An edit has local yields and
loops. A nested match with `in_value` receives its own yields.
The exit list omits returns written by the worker itself.

Suppose `id mark target bind make` is followed by an indented
`..body`. The caller can supply `w : Work := fn` to declare a
worker or `static for cell in [first,last]` to visit the block
twice. Look for the worker’s block requirement in the `exits`
of the scope containing the heading. Any separate guard on the
block still applies.

For a fragment that takes a block, read its `control` array in order.
Each `form` gives a source row. A fixed `expand` gives its arguments
and leaves the helper name private. `parent` and `steps` refer to
zero-based positions in the nearest fragment’s array.
Surface control rows normalize gaps at commas and just inside
parentheses or brackets. A multiline static collection’s optional
final comma does not change the report. Call and type heads keep
their original adjacency. The report keeps a private binding such as
`got := ask(0) handle send 7` when iteration columns can supply
`or return`. The handler can skip `..body` even if no row reads `got`.
The same applies to a `syntax` input. It can supply `?` or a whole
expression such as `(1 / n ?)`. Reading a captured value alone
does not make an otherwise unused binding part of `control`.
Initializers with calls stay visible. For example, `unused := inc(edit n, 1)`
can change whether a later `if n == 1` runs the block. A method can
edit its receiver. A bare `..` argument can select places by name, so
the report also keeps earlier bindings when it encounters `inc(..)`.
An open `syntax` operand in `expand` can likewise supply `..`.

For example, [LECell](../std/byte_layouts.vive) forwards the block.
Its helper tests `size == width` inside a static traversal. Changing
the test can skip a caller’s return even if all exit shapes stay the
same. [ScanBits](../std/bit_indices.vive) clears the bit after
`..body`. A caller’s `break` skips that edit.

Use the API to review structural changes and run affected clients.
The array may omit private bindings and cannot resolve every call.
Matching reports cannot prove that two implementations behave alike.

For a nested fragment call, look under `expansions`. If a caller can
choose the helper, `target` shows the expression that names it and
`operands` shows the arguments before the statement binds its
iteration columns. For `expand op(..)`, the selected
helper can require an input, a local static word or an iteration
name from the current scope. For example, `expand op(out,Price::Fee)`
can stop building if the caller supplies a helper that requires `u8`
and the private fee grows to 256. Look for `Price::Fee` in `constants`
on the call or the input that forwarded the value.

In `expand deliver(dst,quote)`, the caller's helper can expand `quote`.
It can also unpack the pair passed by `expand deliver((dst,quote))`.
An assembly helper can select a fragment from a list such as `[Local]`
or a column in `[(Emit_{tag},1)]` before expanding it. If the provider
declares `Emit_A` and `Emit_B`, a caller can choose either even when
the list is a default and `tag` defaults to `A`.
If you pass `Emit_B` as `first` to an imported helper with the default
`items=[(first,Emit_B)]`, the `first` cell names your emitter. The
second names the helper’s emitter. If the helper selects the first
field as `key` and calls `expand Render([key])`, the next helper
still sees your emitter. An inner list such as `[(job,key),(Local,key)]`
also preserves each pair. Even if `job` is an imported fragment spelled
`Local`, the second row names the helper's own `Local`. Each dispatcher
is reviewed with the operand from its row.
If `quote` defaults to the provider's private `Local` fragment, look
for `Local` and its defaults in `offeredFragments` on the public
template. The numbers in `fragmentOperands` index this list from zero.
A listed fragment can refer to others in the same list. See the
[invoice example](../tests/integration/packages/import_contracts.py).

A caller can also use the supplied name in a call such as `quote()?`.
In the invoice example, `Local` names both a fragment and a worker.
The caller expands the fragment and calls the worker with its default
handling fee. The loop `static for service in [Rate]` passes
`service<Item<u16>>` to `Relay`. The worker stays bound to `Rate`
when `Relay` forwards it in the default list `(dst,quote,price)`.
With a loop over `{service}`, write `{service}<Item<u16>>` to pass
`Rate`. The bare application `service<Item<u16>>` then names a
worker called `service`, even through `Relay`.
A caller can also select a worker from a list, static table or code
family. Review both workers’ inputs, defaults
and exits in `offeredWorkers`. These facts don’t include worker bodies
or headings used only inside the provider’s implementation.

To pass both a literal catalog and a selected catalog through a list,
supply each name. Inside `static for bill in [Sale]`, pass
`` `bill` `` and `{bill}`. A helper can forward them to a consumer in
a default list such as `(dst,price,pick)`. Review `bill::Fee` and
`Sale::Fee` in the call's `constants`. Lists can also supply types
and indexed columns.

Suppose separate loops bind `col` to `i` and `{col}` to `j`.
If a helper takes `syntax key` or `syntax {key}`, pass `col` to select
`i` or `{col}` to select `j`. With `col` supplied, the defaults
`{key}_Fee::Amount` and `Cell_{key}.bit_width` contribute
`i_Fee::Amount` to `constants` and `Cell_i` to `references`.
If you pass `` `col` `` without declaring that quoted column,
`{key}::Amount` reads the catalog `col`, while `{key}_Fee::Amount`
reads `j_Fee`. If you name the first column `` `col` ``, pass
`` {`col`} `` to select `i`. The two columns stay distinct in either
loop order.

Suppose a caller supplies `rows=[Old]` and a fragment iterates
`static for item in rows`. Pass `` `item` `` to a helper's `syntax key`.
Then `{key}.bit_width` reads the fragment's type `item`, while
`{key}_Rate.bit_width` reads the caller's `Old_Rate`. Forwarding
`{key}` keeps both uses. With `` static for {`item`} in rows ``, the
same argument reads the fragment's `item` and `item_Rate`. If a
receiving helper binds a bare column named `key` and forwards `key`,
the earlier row can supply the caller's `Old` and `Old_Rate`. Check
the supplying files in `referencedTypes` before renewing a template pin.

If the fragment binds `item` to its own `Fresh` and `{item}` to the
caller's `Old`, forwarding `item` passes `Fresh` and forwarding
`{item}` passes `Old`. If it binds `` `item` `` and `` {`item`} ``
instead, use `` `item` `` for `Fresh` and `{item}` for `Old`.
Both loop orders keep these files distinct. With a bare `item` column
and an earlier `syntax {item}=Old` input, forwarding `` `item` `` as
the leading part of `{part}_Rate` reads the fragment's `Fresh_Rate`.

With a public input `` syntax `col`=Price `` and one loop
`static for {col} in [Sale]`, pass `{col}` for the selected `Sale`
or `` {`col`} `` for the input. A helper default that reads the
input's `Fee` pins `Price::Fee`. Binding `` {`col`} `` instead
leaves `{col}` available for the input. If the helper reads only that
input, editing the fragment’s private `Sale::Fee` leaves the approval
intact, even when another fragment forwards the input.

For example, supply `New` for `` syntax `item` ``. If
`` static for {`item`} in rows `` selects the caller’s `Old`, an inner
`` static for `item` in [Fresh] `` still leaves `` {`item`}_Tag ``
available for `Old_Tag` and `{item}` for `New`. A caller can also
pass a name through its own column, as in `static for pick in [New]`
followed by `expand Bill(dst,pick)`. That selection can read a catalog
from a different file than `expand Bill(dst,New)`. Review the suppliers
of the selected constants before renewing an approval that omitted them.

Suppose `Bill` passes `[Old]` and `{name}` to `Read` as `list` and
`` syntax `price` ``. If `Read` binds `` `price` `` first in `[Fresh]`
and then in `list`, calling `` Bill(dst,`name`) `` can make `{price}_Tag`
select `Old_Tag`. A helper that reads its `Fee` pins `Old_Tag::Fee`
in the file that supplied `Old`.

A helper can default a word input to `word({left}_{right}::Fee)` even
when its signature puts a list between `left` and `right`. Suppose
those columns supply `(Old,A)` and `(New,B)` and a caller can enable
the expansion. Review `Old_A::Fee` and `New_B::Fee` in the file that
supplies `left`. If the list is `[Spare]` and its only use is in a
permanently skipped statement, `Spare::Fee` stays private.

A list can carry one column of a fixed row into the helper. Suppose
`(code,label)` ranges over `[(A,X),(B,Y)]` and the call passes
`[label]` for `cells` and `code` for `book`. If the helper iterates
`v in cells` and passes `Lane_{book}_{v}.extent` to another helper,
review `Lane_A_X` and `Lane_B_Y`. Neither row selects `Lane_A_Y`
or `Lane_B_X`. Both pairs survive in the body of `static if 2 == 2`
or in the `static else` arm of `static if 2 == 3`. Review these
two layouts before renewing the approval.
If a static test selects only the second row, a list
spelled ``[label,`label`]`` supplies `Y` and the literal name
`label`. In that case review `Lane_B_Y` and `Lane_B_label`.
An inner `static for phase in [1,2]` can repeat the selected call.
With `[label]` and `code`, both iterations read `Lane_B_Y`.
Check that the approval excludes the unused `Lane_B_X` layout.
If an outer `static for n in [0,1]` supplies an extra operand through
`static z := {n}`, the same row can select two layouts. For
`Read(dst,[label],code,z)` and `Lane_{book}_{v}_{phase}.extent`,
review both `Lane_B_Y_0` and `Lane_B_Y_1` before renewing the approval.

Suppose `col` is a public input with default `i`. Passing `col` to the
helper still selects `i` by default. If the caller supplies `j`,
`{key}_Fee` names the caller's `j_Fee` and `Cell_{key}` names the
helper's `Cell_j`. Review both `Cell_i` and `Cell_j` in the provider.

For a syntax list default `cells=[Low,y,x]`, a loop reading
`{cell}_Cost::Value` selects the local `Low_Cost::Value`. The same
price belongs to that entry if an earlier syntax input defaults to
`Low` and supplies the first cell. Each of `x` and `y` keeps its own
supplier. If a quoted input completes a member, as in
`` Fee::pre_`stem` ``, check the matching ordinals in the entry that
declares `` syntax `stem` ``. This applies to a value default as well
as a statement.

To pin a lexical type, catalog, worker or fragment, pass its complete name.
If you pass `Rate` and the caller alone appends `_price`, the provider's
contract can omit `Rate_price`. The application still has to check the
completed name. If an older pin omits an offered fragment or worker,
review its declaration before saving the updated contract.

Each known helper has its own entry with ordered `inputs`. An input
includes its mode and any type annotation after substituting known
syntax arguments. For example,
passing `word` and `2` for `T` and `N` gives `word[2]` for `data:T[N]`.
When the spelling changes, the input also shows the helper’s `annotation`.
If public inputs `a` and `b` both default to `1`, the size alone
can’t tell you which one the call passes for `N`. Check `argument`
on the helper’s input to see the expression passed through the call.
A type application can contain a comma and a name supplied by the caller. In
`expand Give(dst,sizeof<Pair<{T},u8>>(),..)`, look for the complete
size query under `argument`. The next input comes from `..`.
For a captured value such as `Fee::{tag}`, its `constants` show
the selected code values. If two providers write `Item` with different
widths, follow the input’s `references` to the corresponding type
declarations. Check `argument` to see which explicit operand must fit,
including a literal or a place in the generated worker. Suppose
`syntax a` and `syntax b` both accept a literal. Passing `a` to a
helper’s `place` input requires a writable location. The review
shows `a` as the `argument` with that requirement. Switching to `b`
can invalidate a caller that supplied a literal for `b`. The same
rule covers a helper’s `static` input, which needs a constant word.
A typed argument can use two spellings of one field.
Suppose a fragment with `syntax {name}=Original`
binds a private `name` to `Selected` and passes
``[(name,`name`)]`` to a helper. For a row `(book,member)`,
the typed argument `word(Bid_{book}::{member})` reads
`Bid_Selected::Selected`. Reversing the two cells reads
`Bid_name::Selected`. The quoted spelling contributes its letters
inside the catalog name and selects the private column as a whole
member. If the first cell is an unclaimed ``{`name`}``, an enclosing
caller can supply it. The second cell keeps its selected value.
Look under the typed input’s `constants` for values selected through
a public input. With ``syntax `key`=Blue``, a caller supplying `key`
can select `Book_key::Left` in ``word(Book_`key`::Left)``.
If the public input is `syntax items=[Blue]`, a caller can replace
that list with `[key]`. Iterating `book` over `items` and passing
`word(Book_{book}::Left)` includes the same choice. For a caller-supplied
pair, a helper iterating over `[{pair}]` can read both fields of the
replacement. Required syntax inputs can select the same values as
an override of a default.
When a syntax input supplies `in` for a helper’s loop, its typed
arguments still use the columns from that loop’s chosen row.
A caller can also supply a column name as a one-field tuple,
such as `(rows)`. If an inner ``static for {`rows`} in [right]``
uses that tuple as its heading and passes ``[(rows,`rows`)]``,
both cells can select `right`. Check the contract for the
member that the receiving fragment reads with that pair.
For an input type such as `stem{(idx)}`, follow the name after the
suffix is computed. Passing `Right` and `(1+2)` selects `Right3` where
`Right` came from. The helper’s private `Right3` can change without
affecting that selection.
If the helper declares `static idx=4` and receives `3` explicitly,
a public `syntax chosen=left` used elsewhere leaves that suffix fixed.
The approval should include `Right3`. Editing only `Right4` leaves
it intact. When the call forwards a replaceable index, check each
domain it can select.
In a default that also reads `word(tag{key}.max)`, passing
`Left` for `tag` and forwarding a public static input for `key`
adds the domains reachable through that input. In `referencedTypes`,
check their bounds alongside `Right3`. Changing the public input
doesn’t change the fixed suffix or the file that supplied either name.
A static branch or loop that selects a typed input or a default can
have its own `expansions` under `selections`, including inside a
generated worker. A call in another arm can impose a different
width on the same operand. If an iteration supplies the catalog for
`word[book.Price::Size]` and the value for `fee:u8`, check the size
and fee from each row together. Even a fixed code value must fit
the helper’s input type. Within a scope, calls can share an entry when
their requirements and selected helpers agree, including nested calls.
The entries follow first use. Suppose three helpers in
different files each declare `syntax book=Price` and read
`word({book}::Fee)` in a typed default. If their local prices are
11, 11 and 23, raising the middle one to 23 changes the sum from 45
to 57. Before renewing an older approval, review all three entries in
`expansions` in call order. To leave the middle price open, omit
`Price::Fee` only from that entry’s `constants`. If
a helper `Apply(place dst,syntax tag)` calls `expand tag(dst)`,
follow each use of `Apply` into its own `expansions` first.
With `syntax row=(Blue,A)`, `static for (book,label) in [(Blue,A),{row}]`
has one fixed row and one the caller can replace. If the body reads
`word(Fee_{book}::{label})`, check the contract for `Fee_Blue::A` and
the choices available to the caller, such as `Fee_Green::B`
for `(Green,B)`. You can also name the column `` `book` ``
and write ``word(Fee_`book`::{label})``. Review follows the
same pair when that column supplies part of the catalog name.
If a helper iterates ``static for `key` in {bounds}`` and reads
``word(Rate_`key`::N)``, passing the fixed interval `0..1`
selects `Rate_0::N`. Passing `1..1` or `[]` selects nothing.
A public input with an empty default can still supply a different
interval or list.
A caller can also supply one endpoint. If a helper receives `{lo}..2`
with `syntax lo=1`, supplying `0` reaches the value 1 at index 1.
In `static for i, key in 2..4`, `word(Cost_{key}::r{i})`
reads `Cost_2::r0` and `Cost_3::r1`. Under `static if i == 1`,
only `Cost_3::r1` contributes to the approval. A nested
`static for i in 0..2` supplies `i` independently of `key`. To use
the outer index there, bind it as `{i}` in the outer heading.
A later `static i := {delta}` can also give `i` the caller’s value.
Suppose `(i,book)` ranges over `[(1,Fees),(2,Tax)]`. Under
`static if i == 1`, a helper that forwards `word({book}::N)`
from a syntax input to a typed input requires `Fees::N`.
An edit to `Tax::N` leaves that requirement unchanged.

If a helper sets `static live := Gate_{T}::On` and tests
`static if live == 1`, check which calls can select that arm.
Fixing `T` to a name whose flag is zero leaves the arm’s private
prices out of the approval. A caller who can supply another name
can enable the arm.
If a syntax input supplies `(Book,Other)` as the loop’s columns,
look for both names in the selector. With the row `(Pick,Spare)`,
a typed argument `{Book}::Fee` reports `Pick::Fee`. An independent
input that supplied `Book` still reports `Book::Fee`.
The same pair appears when the first name is `B{suffix}` and
the caller can supply `ook`. If the caller can replace the whole
tuple, the selector keeps the input name. Supplying `(Other,Book)`
instead selects `Spare::Fee`, so the review includes that choice too.
The calling fragment can assemble the tuple from separate inputs.
For the row `(A,B)`, the caller can name its columns
`(Book,Item)` or `(Item,Book)`. The helper default
`fee:u8={Book}::{Item}` can require `A::B` or `B::A`.
With no other source for either name, changes to `A::A` and `B::B`
leave this requirement intact.
If two inputs read `Price::{First}` and `Price::{Second}`
from columns of that same row, each can select `Price::A` or
`Price::B`. An unrelated member such as `Price::C` stays out
of the review unless another input can select it.
The same choices appear under `constants` for a direct statement
such as `dst.u8[word({Book}::{Item})] = word(Price::{Book})`.
Both the offset and the stored value can change with the column names.
With a row list passed from another module, the list can supply the
catalog in `{Book}::{Item}`. The literal catalog in `Price::{Book}`
still belongs to the module that wrote the statement.
This distinction also applies to an explicit typed argument such as
`expand Put(dst,{Book}::{Item})` or a default `fee:u8={Book}::{Item}`.
Review the selected members before renewing an older template pin.

Suppose a statement reads `Book::Fee` under that same header.
Supplying `(Book,Item)` selects `A::Fee`. Supplying `(Item,Book)`
selects `B::Fee`. With `({Book},Item)`, only the marked name
is bound, so the bare read uses the lexical `Book::Fee`.
This also applies to `expand Put(dst,Book::Fee)`. If `Put` declares
`price:u8=Book::Fee` and has no input named `Book`, omitting the
price uses the helper’s own catalog. If other reads in the same
scope require two distinct column names, the pair has no third
slot for a separate `Book` column.
If the fragment also takes `syntax {Book}=Cost`, the input supplies
`{Book}::Fee`. A column named `Book` can still select `A::Fee`
or `B::Fee` for the bare read. Check those entries alongside
`Cost::Fee`.

A bare syntax operand passed to a helper can also match a field exactly.
For example, with `static for {fields} in [(A,B)]`, a call
``expand Price(dst,Name,`Name`)`` supplies two spellings. Suppose
`Price` reads `book::{member}` from those two arguments. With
`(Name,_)` it reads `A::Name`. With ``(_,`Name`)`` it reads
`Name::B`. The same header cannot bind both spellings as two
different fields. A second header can bind the other spelling
and make `A::B` reachable.

Two separate headers can supply the parts of one name. With
`static for {x} in [Low]` and then `static for {y} in [High]`,
check `Bid_Low_High::Fee` for a statement that reads `Bid_{x}_{y}::Fee`.

Both `static for` and `static expand` show rows that constrain a call.
The review reads a bracketed list across line breaks as one selector
and keeps its row order. In a statement fragment, you can also break
before or after `in`. If a helper reads `Fee::{key}` for each key
in `[a,b]`, check `Fee::a` and `Fee::b` even when the list starts
on the next line. In `static for k in {xs}`, moving `{xs}` to
the next line keeps `..body` in the same loop. Check for an
earlier separator in `static for left {name} {sep}` followed by
an indented `{xs}`. If the caller supplies `in`, `[a]` and
`return`, the first line selects a row and the next returns.
Review that possible exit.

If an outer row supplies the keywords of
an inner loop, a line such as `A 7` still supplies two cells in
that loop’s list. In `static for i, in act in [A return]`,
`i` is the position, `in` names the first field and `act` selects
`return`. If outer columns supply `static`, `for` and the separator
`in`, the review still lists that return under the inner selector.
A nested row reads its selector before it binds its columns.
With a public `syntax {book}=Left` and `static for book in [Right]`,
an inner `static for item in [{book}]` selects the public input.
Writing `[book]` selects `Right`. If a helper uses `item` to
size an array, its expansion shows that catalog’s width.
A binder such as `slot_{part}` supplies its cell when the operand
uses the same composed name.
With a quoted column `` `Key` `` set to `Left`, the operand
`` `Key`_Pos::{field} `` reads `Left_Pos`. If a caller can set
`field` to `Last`, check `Left_Pos::Last` even when an inner
column binds `{Key}` to `Right`. This applies to byte offsets too.
Two inputs can receive the same name independently. With
`syntax a=Left,syntax b=Left`, a row `static for a in [Right]`
leaves `b` at `Left`. If a nested helper reads `b::Width`,
a private call omitting both inputs selects `Left::Width`.
Use `syntax b=a` to follow the new column and select `Right::Width`.
Passing `Left,Left` explicitly selects `Left::Width` with either
default. A public template whose caller can override `b` may
report both widths. Review the selected widths and catalog members
before renewing affected pins.

If a caller supplies `apple` for `a` and `{apple}` for `b`,
`static for {a} in [Right]` can fill that hole when the helper
reads `b`. It can also replace an enclosing `{apple}` column.
Check `Right::Width` in the template's `expansions` alongside
the width selected by the default call.
With nested `static for a` rows over `[Right]` and then `[Left]`,
supplying `Left,{Left}` can still select the earlier `Right` through `b`.

Another column can supply the member in
`b::{tag}`. If the caller supplies `op` in `expand op(dst,b::{tag})`,
check `constants` on that call for each catalog and member the columns
can select together. If the helper requires `u8`, each selected
value must fit. With `static n := b::{tag}` followed by
`expand op(dst,n)`, the enclosing fragment reads the catalog.
Check its `constants` for the same choices. A condition or a nested
loop such as `static for n in [b::{tag}]` can also select a member.
If a caller supplies `First` for `T`, a row `static for T in [Left]`
can change a later selector `Ink_{First}` to `Ink_Left`. Check the
member prices of `Ink_Left` in the helper that uses this catalog.
For a static binding such as `Bytes_{S}_{T}.bit_width`, check the
resolved type in the public template’s `referencedTypes`. One part
can be an earlier input and the other a selected column. For
`Ink_{S}_{T}::*.len` or an emitted `word[Pair_{S}_{T}::Size]`,
check the selected count or price in `constants`. For a nested
helper, inspect its entry in `expansions` even when the call
omits the syntax input.
A compiler can report additional prices or layouts for the same declaration.
[Pin those names](#pin-a-public-promise) to enforce their current values.
A required input in `..` uses its public role. With
`` syntax `key`=Left `` and `static for {key} in [Right]`, forwarding
a required `syntax key` selects `Left`. Passing `{key}` selects `Right`.
A statement fragment selects nested helpers before its own loop runs.
With `syntax book=First`, `expand Read_{book}(dst,x,book)` selects
`Read_First` by default. Inside `static for book in [Second]`, the
helper’s `word[book::Width]` reads `Second::Width`. Both the helper
and the selected width matter to the caller.

In a generated worker, suppose the family declares `{T}=First` and
the worker has a private `static for T in [Second]`. A caller who
supplies `T` can select `Read_T` through `Read_{T}`. If that helper
uses the column for its input width, check `Second::Width` too.

A caller can also name part of a catalog. Suppose `Read` declares
`syntax key=L,n:u8={key}eft::Width`. In `static for column in [Right]`,
`expand Read(dst,L)` reads `Right::Width` when `column` is `Left`,
`Righteft::Width` when it is `L`, and `Left::Width` with an unrelated
name. Omitting `L` keeps the helper’s default in its own scope.

Only inputs forwarded by name with `..` carry a `name`.
If a relay unpacks `(dst,Key)` or `(dst,..)`, review the nested
call. A default such as `sizeof<{Key}>()` can depend on a private
type at the site supplying the list. Older draft pins can omit this
call or its references. Review the changed aliases and defaults
before replacing the pin.
A caller can receive several lists at once. If `tail` holds
`(dst,..)`, exchanging the arguments in `expand put(tail,(dst,..))`
can change which file supplies `Cell::Base`. Both lists still have
the same expanded spelling. Compare `source` for the order and
`constants` on the call and in `operandLists` for each price.
Likewise, `expand put(dst,arg,Cell)` can pass two names spelled
`Cell` with different types for a worker input. When `arg` comes
from an earlier call, follow `source` on the call and on each
substituted syntax `argument` back to its supplier’s `roles`.
A helper’s list default can pair the public inputs `root` and
`leaf`. When a row binds `(p,q)` from that default and passes
`{p}_{q}`, the operand’s `source` is `{p}_{q}` and its `argument`
is `{root}_{leaf}`. If a second helper forwards it as `key`,
the `source` becomes `key` and the `argument` stays the same.
For `expand put tail`, follow `tail` to the helper input that
supplied it. A list rendered as `(dst,Cell,Cell)` can have
`(dst,arg,Cell)` as its `source`.
Review that order before replacing an older draft pin.
With `syntax gap=..`, check which inputs precede `gap` and the
defaults applied by `expand put(dst,gap)`. For example, an earlier
`Key:word=23` can supply the name `Key` in `sizeof<{Key}>()`.
The same lexical name applies in `Box<Box<Key>>`, even if the
caller supplies the whole type as a syntax argument. In
`Key[Key::Line.cells]`, the same spelling selects a type and a
catalog. Older draft pins can miss the alias or the count when a
live input with that name has an initializer.
A syntax default can supply a type inside a statement. With
`syntax repr=Local` and `x:repr := 1.0`, check `Local` in
`referencedTypes`. A conversion such as `{repr}.from_bits(raw)?`
and an offered `Local.from_bits` operation also depend on `Local`.
An unused default or a field label alone does not select that type.
Quoted and plain syntax inputs remain distinct in a local annotation.
If a statement loop uses a column as a type, follow the supplying
input through each row. A caller-supplied list or a list default
retains each cell’s original file and spelling. Suppose `Rows` receives
the literal name `first` in a list or code catalog. Its own default
`syntax first=third` cannot rename that cell. Bound as `key`, the
cell selects `Fee::first` in `word(Fee::{key})` and `Lane_first` in
`sizeof<Lane_{key}>()`. Review both selections whether `Rows` passes
these expressions to `Read` or `Read` uses them as defaults.
With `codes Keys = first=1 third=2` and `static for i,key in Keys`,
a test `static if {i} == 0` selects only the first row. Changing
the unused `Lane_third` leaves that approval valid.
If the helper writes `static for key in [first]` itself, the cell
reads its input `first`. Omitting the input supplies `third`.
A direct query such as `Lane_{key}.extent` then selects `Lane_third`.
For a pair such as `` [({rows},`rows`)] ``, a caller can select
`left` for the first cell while the second still spells `rows`.
If the helper passes `sizeof<Lane_{a}_{b}>()`, review `Lane_left_rows`
for that binding. A separate quoted column can supply the second cell.
If `{role}` passes unchanged in a list, a loop in the receiving helper
can still bind it. For example, when `` static for {role} in [`T`] ``
binds a caller’s `Old` layout, a later `{item}.extent` read of that
cell selects `Old` in the caller’s file. Review its width even if
another cell comes from a different caller.
A helper with `syntax prior=item` can loop over
`(item,enabled) in pairs` and pass `Pair_{item}_{prior}` to another
helper under `static if {enabled} == 1`. If the receiver reads
`ty.bit_width` from that name, review both `Pair_X_X` for the
default `[(X,1)]` and `Pair_Y_Y` for an override `[(Y,1)]`.
The copied column keeps the two positions equal.
If a static input enables that read through `static bit := active`,
keep the caller’s bindings for the pair. A fixed zero in place of
`active` can skip the read and leave its layout private.
If a caller iterates `[(A,X),(B,Y)]` and supplies `book,label` to
a helper with `syntax cells=[label]`, forwarding `cells` passes
`[X]` and then `[Y]`. A receiving loop over `v in cells` that passes
`Lane_{book}_{v}.extent` selects `Lane_A_X` and then `Lane_B_Y`
in the file that supplied the literal prefix `Lane_`. Changes to
`Lane_A_label` or `Lane_A_Y` leave this approval valid.
When `A` and `B` from `helper` are imported as `Lane_A_one` and
`Lane_B_one`, a loop over `codes Labels = one=1` can read
`Lane_{book}_{k}.bit_width` directly or pass it to another fragment.
For calls with `B` then `A`, check the two entries in
`matchedImports` before renewing the approval. `Lane_B_one` selects
`helper.B` at the first call. `Lane_A_one` selects `helper.A`
at the second call.
Two fixed calls can use the same catalog in separate expansions.
With `codes Labels = spare=1 paid=2`, let a helper loop over
`index,k in Labels`, bind `static pick := 1` and pass
`Lane_{book}_{k}.extent` only under `static if {index} == pick`.
Calling the helper with `A` and then `B` selects `Lane_A_paid`
and then `Lane_B_paid`. Neither call adds the unused `spare`
layouts. Review the ordered expansions before renewing the approval.
With `syntax {left}=unused`, a loop `static for {left} in [right]`
can pass `[left]` to a helper. By default the cell names `left`.
Passing `left` as the column name makes the cell select `right`.
If the helper reads `Fee::{key}` from the cell, review both prices.
If the same column supplies a pair in `Fee_{side}::{key}`, include
the price selected when both cells become `right`.
With `syntax rows=[left]`, a fixed row can pass `{rows}` to a helper
that forwards it as `{cells}`.
A caller can still pass `[right]`. If the next loop selects a fee
from that list, check both member prices. For a bare input
`T` beside a `{T}` column, `[T]` supplies the input and `[{T}]`
supplies the column. A list default reads earlier
inputs at its declaration. Check their types even when a later
column reuses the input or type name. For example, pass `Wide` to
`syntax T, syntax saved=[T]`. Inside `static for T in [Narrow]`,
a loop over `saved` still supplies `Wide`. A loop over `[T]` there
supplies `Narrow`. If you pass the item to a helper that reads
`key.bit_width`, check the selected alias in `referencedTypes`
before replacing an earlier draft pin. For `[{stem}_{Side}]`, if
`stem` is `A` and a marked column fills `{Side}` with `left`,
the helper reads `A_left` even inside its own `Side` loop. In a
closed call, changing only `A_right` leaves this selection intact.
The column can also read an input. With `syntax rows=[A_{Side}],
syntax side=left`, iterate `rows` inside `static for {Side} in [side]`.
Check `A_left` in the template pin even when the list has just one item.
With `syntax rows=[B_right,{stem}_{Side}]` and caller-supplied `stem=A`,
check the fragment's `B_right` and the caller's `A_left`. Putting either
item in a new list such as `[{item}]` preserves its supplying file.

Suppose `Choose` declares `syntax offer=T` and calls
`expand Enter(dst,Old,[offer])`. The private helper takes
`syntax T, syntax items` and forwards an item from `items` as
`key` to a helper that reads `{key}_Tag.extent`. When the caller
omits `offer`, check `T_Tag` in `Choose`’s file. The input named
`T` in `Enter` cannot rename that item. A caller supplying `Old`
selects its own `Old_Tag`.

With `[offer,{role}]`, the first item keeps that same scope.
If `Enter` binds `{role}` from `[T]`, the second item uses
the `Old` passed to its `T` input. If it binds `{role}` from
`[Fresh]` in its own file, check that file’s `Fresh_Tag`.
Forwarding both items to another helper keeps these selections.

Suppose the caller supplies `[Blue]` and the fragment passes
`{item}_Rate` from that list to a helper. Check the caller's
`Blue_Rate` in the template pin. With `Rate_{item}`, the file that
wrote `Rate_` supplies `Rate_Blue`. This applies to both types and
catalogs, even if each file defines both names.

Suppose a public fragment passes `[New]` and `{price}` to an
imported helper with `syntax list,syntax {item}=item`. The helper
nests `static for {item} in [Fresh]` inside `static for {item} in list`
and passes `` [`Slot`] `` to a second helper. When the caller supplies
`` `Slot` `` for `price`, that list can read the outer column.
If the second helper iterates the list as `id` and reads
`{id}_Row::Fee` and `sizeof<{id}_RowT>()`, check `New_Row::Fee`
and `New_RowT` in the file that supplied `[New]` before renewing
the approval.

A closed list also keeps the supplier of each name when a helper
has an input of the same name. Suppose `Enter` declares
`syntax T, syntax key, syntax items=[key]`. In
`expand Enter(dst,Fresh,T)`, the list contains the caller’s `T`.
If `Enter` forwards each item as `key` to a helper that reads
`Book_{key}.bit_width`, review `Book_T`. Passing `[T]` explicitly
gives the same result. Changing the default in `Enter` to
`items=[T]` selects `Book_Fresh`.

A private syntax input can also name a column. Suppose `Enter`
declares ``syntax key={`T`}, syntax items=[key]`` and places
`static for item in items` inside `static for key in [Fresh]`.
With those defaults, the nested helper reads `Book_Fresh.bit_width`.
Editing `Book_T` leaves this approval intact.

A closed `static if` can pass only some rows to a helper.
For the tuple list default ``[(0,{T},`T`),(1,Spare,Spare)]``,
suppose `{T}` selects `Old` and `` `T` `` names the literal catalog
`T`. A call that reads both catalog cells on row 0 reviews `Old`
and `T`. On row 1 it reviews only `Spare`. If it skips both rows,
the call contributes no catalog read.
Writing the list directly in a loop can change the first cell.
If a nearer column there binds `{T}` to `Fresh`, row 0 reviews
`Fresh` and `T`. The same condition still selects the rows.

A helper can forward a list item and a second column to another
helper that forms `Fee_{tag}_{lane}`. If the selected pairs are
`(Fresh,L)` and `(Spare,R)`, review `Fee_Fresh_L` and `Fee_Spare_R`
in the file that supplies `Fee_`. Editing `Fee_Fresh_R` leaves
this approval intact. Even when a helper forwards an unfilled hole like
`` {`side`} `` to an unused input, the approval records both pairs.
The same applies to `{unused}` when no column binds `unused`.
If your earlier pin omitted these layouts, review them before renewing it.

With a literal list `` [(Fresh,`L`),(Spare,`R`)] ``, a call like
`` expand Price(dst,tag,`side`) `` also keeps the pair on each row.
If `Price` reads `Fee_{tag}_{lane}::N`, review `Fee_Fresh_L::N`
and `Fee_Spare_R::N`.

If the first pair is `(Fresh,0x1)`, review `Fee_Fresh_0x1`.
A syntax cell keeps its spelling in a name, including quoted letters
and leading digits. With `static lane` or `static {lane}`, the
same integer selects `Fee_Fresh_1`. A later helper receiving the
static integer as syntax still sees `1`. Passing `{(0x1+1)}` for `lane` selects
`Fee_Fresh_2` on that row. The expression uses the catalogs visible
where it was written.

Suppose `(tag,n)` ranges over `[(Fresh,1),(Spare,2)]` and
`lane` receives `{(n+step)}`. If a caller can change `step` from
its default of `1` to `0`, the first row can select `Fee_Fresh_1`
as well as `Fee_Fresh_2`. The second can select `Fee_Spare_2`
as well as `Fee_Spare_3`. Review the reachable prices even when
another helper joins the name. If a caller also supplies `tag`
through a list, follow both the default label and its overrides.
With `static if n == 1` on the call, only the first row selects
prices and input layouts. Passing `n` as a static helper input
and testing it there has the same effect. If column `g` holds
`u8(flag)` or `-flag` and the caller supplies `flag`, review each
row that can pass the test. Writing `static selected := g` inside
the loop and passing `selected` keeps that row’s value.
An extra list argument such as `[0]` leaves that choice intact.
If you copy `flag` to `before` before the loop, `u8(before)` can
still vary. A neighboring cell fixed at `1` cannot pass a test for `2`.

A caller can also supply a name. Suppose `Read` has a static
input `value`, passes `[{value}]` to a helper, and the helper
forwards `slot` or `{slot}` from that list to `Measure`.
If the caller supplies `nameof(Buyer,1)` and its label is `Blue`,
`Measure` reads `Blue` from the file defining `Read`, even if
the caller declares another `Blue`. With `syntax value` and the
argument `Blue`, it uses the caller’s layout. Compare selected prices and layouts
before renewing a changed approval by hand.

For a later input `n:Fee_{tag}_{lane}`, inspect the type selected by
each row. A static `lane` of `01` or `0x1` selects `Fee_Fresh_1`
when `tag` is `Fresh`. A syntax `lane` selects `Fee_Fresh_01` or
`Fee_Fresh_0x1`, respectively.

With `static tag`, `syntax lane` and rows `[(1,1),(2,index)]`,
the first row selects `Fee_1_1`. A public `static index=1` selects
`Fee_2_1` by default. Passing `2` selects `Fee_2_2`, and passing
`i8(-1)` selects `Fee_2_-1`. An edit to any of these second-row
types changes the approval. An edit to `Fee_1_2` leaves it intact.

Suppose the second column is `side` and the caller passes
`` `side` `` for `lane`. A helper can read the literal layout
`side` with `{lane}.extent` and still read `Fee_Fresh_L` and
`Fee_Spare_R` with `Fee_{tag}_{lane}.extent`. Review all three.
The same distinction applies when a helper forwards a bare static input
in quotes. For `static n` bound to `0x2`, passing `` `n` `` for `lane`
lets `lane.extent` read layout `n` while `Fee_{tag}_{lane}.extent`
uses the suffix `2`. Follow both reads on each row.

Now pass `` [`side`] `` as `labels` and `Fee_{tag}` as `row`. A
helper with `static for v in labels` that reads `{row}_{v}.extent`
uses the quoted name `side` on both rows. Review `Fee_Fresh_side`
and `Fee_Spare_side`. Editing `Fee_Spare_R` leaves this approval intact.

A public input can enable one row while another stays inactive.
In `static for (active,name) in [(gate,A),(0,B)]`, let
`static if active == 1` guard a helper call passing `[name]`. If the
helper reads `Cell_{item}.extent` for each item, review `Cell_A`.
Editing `Cell_B` leaves the approval intact because its row supplies zero.

The caller can supply a protected column. Under
`` static for {`Y`} in [1] ``, a call `` expand Bind(dst,`Y`) ``
can supply `{gate}` as one even inside `static for gate in [0]` in
`Bind`. Review the layout a helper reads when that input enables the call.
This applies to both `syntax gate` and `syntax gate=0`.
Passing `` {`Y`} `` itself can select a different name in a
helper's default. Review the member in the file that supplied its
catalog.

Suppose a public `syntax key=Other` names the column in
`static for key in [Active]`. Passing `Gate` for `key` makes
`static if Gate::On == 1` read `Active::On`. Review `Active::On`
before renewing the approval. A wholly literal `Gate::On` used only
when the column has a different name stays private.

The first segment can itself be open. Suppose a caller supplies
`[{Slot}_left]`. The nearest marked column at the read or forwarding
call supplies `{Slot}`. Suppose that column iterates `[A,key]`, with `key`
supplied as `A` by the caller. The two `A_left` names come from
different files. If both types are used, the contract records both.

For a default `syntax items=[{T}]`, suppose the caller binds
`{T}` to `Old` and the helper binds `T` to `Fresh`. An applied
default that reads the item as a catalog selects `Old`. If the
helper binds `{T}` to `Fresh`, it selects `Fresh`. Writing `[{T}]`
directly inside the bare `T` loop also selects `Fresh`. Given
`syntax K=T`, the helper binds bare `T` with `static for K` and
marked `{T}` with `static for {K}`. With `syntax {K}=T`,
`static for {K}` uses the whole input and binds bare `T`. Without
the caller’s `{T}` column, the supplied `T` can fill the open slot.
If the helper declares `syntax K={T}` and the caller omits `K`,
`static for K` binds `{T}` and the list reads `Fresh`. An explicit
`{T}` argument supplies `Old` as the column name and the list reads
`Old`. Suppose the caller binds `({T},{Old})` to `(Old,Spare)`.
With the default `K={T}` and `static for {K}`, a list default
`[{K}]` reads `Old`. The independent `[{Old}]` reads `Spare`.
An earlier bare `K` loop takes precedence over a quoted input
`` `K` `` at `static for {K}`. Check the selected catalog before
replacing an earlier template pin.

A public syntax input can also name the enclosing column.
Suppose the caller declares `syntax col=Other` and loops
`static for col in [Second]`. A helper with `syntax K=T, syntax L={K}`
passes `L` as `M` to another helper. Inside `static for {M} in [First]`,
the list default `[{T}]` selects `First`. Passing `{T}` for `col`
instead selects `Second`. Both catalog reads affect the approval.

A literal type used only in a private statement row stays private.
In the [domain conversion example](../tests/integration/packages/import_contracts.py),
`Local(word(Charge_{(K+1)}(value)))` uses two domains on the same row.
The template selects `Charge_1` when `K` is 0. Changing its upper bound
from 12 to 13 requires a new approval. Changing the bound of `Local`
can also change whether 13 passes, but the approval still holds.
Pin the provider's source revision or packed artifact to keep that
private implementation fixed.

When a loop offers a conversion or catalog field to a caller, follow
each cell back to its supplier. For a forwarded list, a constant like
`` `batch.0.1`::Item.cells `` identifies the first row’s second cell.
The positions start at zero and refer to the first occurrence of that
written operand in `batch`. If one cell supplies the type for `.from_bits`
and another supplies the catalog for `::Item.cells`, the contract follows
both declarations in their supplying files.
The optional `defaults` pairs give zero-based positions and expressions
written by the helper. An input also shows `default` when earlier
arguments change that expression. Check `constants` for code reads in
input types and defaults.
If both `syntax a={first}` and `syntax b={second}` resolve to
`Cell`, check each input’s `references` for a qualified layout
such as `wire.Cell`. Exchanging the suppliers can change
`x.{a}.stride` and `x.{b}.stride` while leaving the same two
layouts in `referencedTypes`. Check the same input order when the helper
supplies the names to a nested heading such as `fn(x:{a},y:{b}):word`.
For example, `expand Bill(dst,x<b"{}",4>(3))` can supply two syntax
arguments after `dst`. The helper may discard the first and use
`4>(3)` as a condition. The braces belong to the byte string.
Older draft pins can omit the call. Before updating one, review
the helper’s newly listed defaults and code values.

A syntax input can change whether a helper takes its default.
Suppose `Bill` takes `place dst, syntax a, syntax b, price:word=1`
and discards `a` and `b`. In
`expand Bill(dst,{n}<6,4>(3),word(Fee::Base))`, supplying `Name`
for `n` keeps `Name<6,4>(3)` together as one argument. The price
defaults to 1. Supplying `4` separates the comparisons and passes
`word(Fee::Base)` as the price. Look for both entries in
`expansions`. An earlier draft pin can omit the second one.
To keep the two comparisons separate, write
`expand Bill(dst,({n} < 6),(4 > (3)),word(Fee::Base))`.
Both callers now pass the price.

In `expand Bill(dst,n<6,4>(3),Fee,m<6,4>(3))`, suppose `Bill`
takes four syntax inputs `a,b,c,d` after `dst`. Supplying `4,Name`
puts `Fee` in `c`. Supplying `Name,4` puts it in `b`. If `Bill`
uses `syntax gap=..` to pass `c` to another helper, check that
helper’s defaults and `constants`. Older draft pins can miss a read
of `Fee::Base` even though both calls have the same argument count.

A caller can supply each dot separately. Suppose `Bill` declares
`syntax dot=.` after `c` and calls `expand Relay(dst,Local,dot)`.
If `Relay(place dst,syntax c,syntax first,syntax last=.)` calls
`expand Read({first}{last})`, the first dot comes from `Bill`.
Check `Read` for the price of `Bill`’s `c`. Reversing the dots
would make `Read` use `Local`. A helper chosen by the caller
can repeat a single dot, as in `{first}{first}`. Check the
`forwarded` names before refreshing an older pin.

In `expand op(dst,n<6,Worker,4>(3))`, supplying `4` for `n`
lets the caller’s helper `op` receive `Worker` as a separate
argument. The same choice can reach `op` through a list. For example,
a relay that receives `(dst,n<6,Worker,4>(3))` as `syntax request`
can call `expand op(0,request)`. The caller’s helper can unpack
`request` and use `Worker`. Review that fragment in `offeredFragments`
before updating an older pin.

A default such as `syntax start=Name<6` can supply the opener
in `expand Bill(dst,{start},4>(3),word(1))`. Here the second
syntax input takes `word(1)` and the price defaults. One call
can combine both rules. With that same `start` and `n=4`,
`{start},4,5>(3),{n}<6,4>(3)` fills three syntax positions.
If your client supplies punctuation absent from the provider, also test
that call after updating the package. Its argument list may not
appear in the provider’s report.

The input type shows known code values. If the caller supplies `Sizes::*.len`
for `N`, the count comes from the caller’s file.
If that caller can choose `Ink_{shade}::*.len`, check each matching length.
With a helper from another file, `N=Ink_B::*.len` distinguishes the caller’s
count from the helper’s own `Ink_B::*.len`. Read the original expression to
see which count is doubled in `2*N+Ink_{shade}::*.len`.
For a fragment that contributes catalog rows, read its `patterns`
and any `selections`. An explicit `Price::Low` appears in the
fragment’s `constants`. For a bare `Low` in a `u8<Price>` column,
look under the family’s `constants`. Two files can give that same
selection different values.
For `expand Member(Ink)` with inputs `syntax book, syntax label=Red`,
a row using `book::{label}` reads only the caller’s `Ink::Red`.
The catalog keeps its scope through a chain of private fragment calls.
If the last helper reads only `Red`, changing another label leaves that
requirement intact.
If the family passes an overridable label, check the other members too.
For `expand Member(Ink_{shade})`, a key such as `book=Ink_B::Red`
identifies a caller’s choice. The fragment can also read its own
`Ink_B::Red`. Compare both prices.
A default that reads `{book}::{item}` can pair a lexical catalog
with a selected label, or the reverse. Each price appears in the
corresponding expansion’s `constants`.
A protected column from the caller can supply a member or a suffix
even when a statement row binds the same input. For `Toll_{item}::Rate`,
compare the matching `Toll_` catalogs visible to the helper.
Suppose a closed fragment binds `K` to `right` and passes `` `K` `` as
`syntax tag`. Inside `static for {tag} in [left]`, passing bare
`tag` to a helper with default `word(Fee::{field})` promises
`Fee::right`. Passing `{tag}` promises `Fee::left`. Compare the
selected price before renewing an older contract.
If the fragment accepts `syntax rows=[left]` and binds `K` in
`rows`, the caller can pass `[right]`. Check both members in the
promise for the helper receiving bare `tag`.
If a forwarded name supplies the entire type in `sizeof<{item}>()`,
look for the type from the file that supplied the name. An intervening
row can select a second type by rebinding `item`.
Suppose nested rows bind `{book}` to `Fee` and `` `book` `` to
`Other`, with no bare `book` binding in the fragment. If `expand Read(..)` supplies
`book` and a default reads `{book}::Base`, check `Fee::Base` in
the expansion before refreshing a draft pin.
Check private rows even when the caller supplies no syntax. For
example, a helper with `syntax {key}` can read the price
`T::Price` and the size of `Bytes_Right` when a fragment binds
`T` to `Right` and forwards `` `T` ``.
Signatures, typed fragment inputs, generated headers, captured roles,
aliases and visible fields can refer to types with no exported spelling.
`referencedTypes` reports each accessible shape under its checked identity.
For example, a caller can
read `row.child.n` through `pub type Row = Branch` even if the library
keeps the names of both records private. A public alias for `bytes<P>`
also exposes the field widths and byte order of the packed layout `P`.

When nested columns share a name, a caller can change which one
supplies a type. `referencedTypes` includes the private types that each
[matching column](../../surface/BUILDING.md#inspect-a-call) can select.

The `frames` object includes exported layouts and private layouts used
by public procedures, inherent methods, signatures and declaration
families. Exported layouts use their public labels. Suppose `pool.vive`
defines a private `frame Pool` and a public `signature Borrow(%Pool.ready)`.
A facade that reexports only `Borrow` reports `frames["pool.vive::Pool"]`.

For an exported frame used as `%Deque.capacity`,
`frames.Deque.slots` lists storage types in order, with `vacant` for an
untyped slot. `exposed` maps visible names to zero-based positions and
`states.capacity` lists the live positions. The contract follows private
storage types through `referencedTypes`.
Removing an exposed field or a state can break a caller without changing
any procedure’s entry or exit.
A generated layout reports `public` and the slot `names`.
The file that instantiates it owns the layout and can use unexposed
fields. Look under `patterns` for interpolated members and states.

A declaration family’s `references` identifies imports used by the
declarations it generates. A checked key starting with `%` names a frame
or state. For example, if two imports exchange the aliases `L` and `R`,
a worker using `%L, %R` changes even though both layouts are still present.
For a pattern such as `x:Tag{suffix}`, `matchedImports` also shows the imported
names that a caller can select. Each pair gives the name and its checked type.
Check the same pairs for `K_{key}.bit_width` on a fragment or a
nested expansion. Changing which import supplies `K_R` can alter
the width even if the ordered layouts stay the same. A column
fixed by `static for key in [R]` selects only `K_R`. Check
`matchedImports` for queries in scalar defaults and arguments
and for open byte selectors such as `src.K_{key}[0]`. A change
of import can switch the byte order for the same key.
For `stem{(idx)}.bit_width`, supplying `W_` and a replaceable
index can select imports named `W_3` and `W_4`. A fixed `0x3`
selects only `W_3`. Neither case selects `W_spare`.
A public fragment without syntax inputs can pass `Frame,4K` to a
private helper. For `{stem}{size}.bit_width` this selects `Frame4K`.
Changing `FrameHD` keeps the approval.
If `size` is `Amount::Tag` and the helper defaults `key=Frame{(size*2)}`,
the approval follows the code value where the argument was written.
A value of 3 selects `Frame6`. Changing the tag to 2 selects `Frame4`
and requires a new approval. With public `syntax book=Amount`,
passing your own book can change the value of `book::Tag`. Review
also covers the other names the helper can select through that input.
Follow a computed name through the controls that select its row,
even when its layout is an argument to another fragment.
In `Book_{(Fee::{part})}`, follow the cell that supplies `{part}`.
If that cell selects `First` and `Fee::First` is 1, check `Book_1`
even when the whole input `part` says `Left`.
A relay that calls `expand Next(dst,part)` carries both spellings
to `Next`. Its own body can use just the whole name. A helper with
`syntax {tag}` can forward that hole with `expand Next(dst,{tag})`
even inside `static for tag in [Left]`. Include the names a protected
caller column can still select. In
`Book_{(Fee::{part}*10+Fee::{peer})}`, a fixed `peer` leaves
the choices for `{part}` open. If another helper receives
`Book_{(Fee::{part})}` and reads `{book}::X`, review the selected
book’s `X` in the public entry that supplied `part`.
Use the same cell for `Cost_{(Fee::{part})}::N` in a statement or
default. If you fix the input to `First` and no other cell supplies
the hole, edits to `Book_2` leave that approval unchanged.
For `Book_{(Fee::{part})}[0]`, the approval records the selected
table's result type. Forward `Book_{(Fee::{part})}::fee` to a helper
that indexes the name and it records the type of `fee`. Changing
the stored cells alone needs no new approval.
If a private helper reads `sizeof<Gate_{(K+1)}>()` only for
`K == 0`, the approval includes the layout of `Gate_1`. A separate
literal read of `Gate_2` in that statement stays private.
In `static for (P,J) in [(Gate,1),(Door,2)]`,
`sizeof<{P}_{J}>()` selects `Gate_1` and `Door_2` even without
a guard. The loop never combines `Gate` with `2`.
If two imports `Left` and `Right` each define `Cell_1` and `Cell_2`,
`sizeof<Left.Cell_{(K+1)}>()` selects a type from `Left`.
For `(M,P,J) in [(Left,Cell,1),(Right,Cell,2)]`,
`sizeof<{M}.{P}_{J}>()` selects `Left.Cell_1` and `Right.Cell_2`.
A row can also generate the module in `sizeof<Mod_{(K+1)}.Tag>()` when
the member `Tag` is fixed.
Outside a loop, `Mod_{(pick+1)}.Cell_{(pick+1)}` uses the same
decimal amount in both positions. For `pick=1` it selects
`Mod_2.Cell_2`. Neither `Mod_02` nor `Mod_2.Cell_1` matches.
A grouped input in `{n} +% sizeof<{M}.{P}_{J}>()` keeps the same
selections when the caller supplies `(1 +% 1)` for `n`.
In ``expand Store(dst,sizeof<Left.Cell_`J`>())``, the quoted
component takes its value from the caller’s column `J`.
If a public static input `pick` must equal `N` in the row
`(P,N) in [(Gate,0),(Door,1)]`, check `sizeof<{P}_{(pick+1)}>()`
against `Gate_1` and `Door_2`. The same condition on raw syntax
can admit other spellings. For a static value equal to one, a plain
name piece `{pick}` can spell `1` or `true`. A static value of minus one
can select `Gate_-1` through `Gate_{pick}`. In `pick == ~0`, the
complement takes its width from the input, so both `u8(255)` and
`u16(65535)` satisfy the condition.
Check selected layouts in static tests and bindings too. If a row
stores `static width := P.bit_width / 8` and tests
`static if {Q}.bit_width == 32`, look for both selected types even
when only `width` appears in the resulting assignment. This also
applies if you use `static enabled := N == pick` followed by
`static if enabled` to select the tuple. A protected
column that enables the test can also supply a name to a helper.
When an instruction such as `type.size(dst, Role_{key})` selects a
type, look for its layout among the fragment’s referenced types.
This also applies to a family that emits a function or procedure.
If that family declares `type Role_{key} = u8[3]` and its worker
reads that type, the external namesake stays private.
A public input can also select the operation in `type.{op}` or supply
its whole name, as in `syntax query=type.size` and `{query}(dst, Role_{key})`.
If one input spells both names in `type.{key}(dst, Role_{key})`,
only layout operations select corresponding types. For example,
`size` selects `Role_size` and `align` selects `Role_align`.
If `type` is an import alias, a value arm can call its `size` worker
and pass a place. The namesake layout stays private even when you
forward that expression to another fragment.
If a guarded helper receives a protected caller column as
`static key`, check the helper’s layout for `sizeof<{key}_Size>()`.
A second `static for key in [{key}]` copies that value, so the
same layout stays in the approval. With `syntax key`, the caller
can supply the leading name. Evaluating `static copy := key` in
the helper makes `{copy}_Size` select the helper’s layout.
If a protected input supplies the tuple’s `flag`, testing it through
`static enabled := flag` and `static if enabled == 1` keeps the same
layout in the approval when the helper receives the original label.
When a fragment delegates a width query, look for selected import
pairs on the public fragment too. A helper’s omitted `syntax prior=T`
can follow a later `T` column. `syntax prior={T}` keeps the earlier
selection. Editing an alias used by neither the selected query nor
another part of the contract leaves the approval valid.
If you pass `Count` for `syntax Name` and `1` for `i` to an
imported helper with `codes Offset = Tag=1`, check both aliases.
The worker type `Pick<Name{(i+Offset::Tag)}>` uses your `Count2`.
The field `buf.Name{(i+Offset::Tag)}[@0]` uses the helper’s `Name2`.
Inside `static for row in [2]`, `Pick<Name{row}>` uses your `Count2`
and `buf.Name{row}[@0]` still uses the helper’s `Name2`.
With `i` fixed at `1`, a loop over `[i]` or `[{i}]` makes `Pick<Name{(row+1)}>`
use only `Count2`. Editing an unused width such as `Count3` leaves
that call’s approval unchanged.
If the helper takes `syntax group` and writes `i+group::Tag` for
both suffixes, passing your `Offset` with `Tag=2` selects your
`Count3` and the helper’s `Name3`. Check that the offer names those
layouts even when the helper has its own `Offset`.
Save both layouts in `template.referencedTypes`. An approval that
omits the byte format leaves its order open.
A generated `frame State` can shadow a provider’s `State`. If a static
branch or an empty loop can omit the local layout, the worker may still
use the provider’s layout. The contract includes both possibilities.
A declaration keyword supplied by a loop or a family operand can also
select a layout. Its field and slot types contribute to the same review.

Procedure facts include the defining owner and name in `definition`.
Each method binding reports the obligations, effects and guarantees of
its own specialization. A public target also identifies its definition as
`owner::name`, even if the module re-exports only the method. Requirements
use the same spelling to distinguish methods in different files.
A public generic can require a method with no exported spelling.
A nominal type can supply an implementation of a method from another
module. In both cases, `referencedBindings` reports the choices available
through the selection. For example, `std.slice_natural_order` supplies
an implementation of `slice_order_by.compare_by` for `NaturalSliceOrder`.
Removing a binding can break a caller even if the generic’s parameters
and requirements stay the same. If the method has its own body,
`fallback` records its obligations for calls without an exact binding.

A receiver binding selects its worker's body once. With
`bind compare_by<Ascending,_> rank_by_value`, use
`bind compare_by<Ascending,word> rank` to specialize the method for
`word`. A binding for `rank_by_value<word>` applies to calls made
directly to `rank_by_value`.

When a method selection is implicit in `requires`, `applications`
gives its defining name and ordered type arguments. For example, a caller that
needs `pair<A,B>` can lose an implementation if an intermediate worker
switches to `pair<B,A>`, even with the same set of bindings. The report
also follows selections through private helpers when an exact binding
satisfies the call or the default body imposes no type requirements.
Selecting a worker that calls a foreign function can prevent an
existing caller from spawning the worker. A nested selection that depends on
using a specific default appears with that default. If the caller also
makes the nested call directly, its own entry records the selection.
An application can have its own `requires` when a call needs a
particular permission. If one call spawns `pair<A,B>` and another
uses `pair<B,A>` synchronously, only the first tuple needs
`workerSafe`. Worker safety and isolation propagate through private
helpers. For a restricted call, the report traces input paths through
ordinary helpers. If a helper passes the second input first, a grant
on that input becomes a grant on slot 0 of the selected method.
An unresolved input can leave only the `workerSafe` duty on the
application. The enclosing call still has to pass its concrete check.

If a caller holds a resource without an implicit disposer across
the call, the application requires `faultFree`. If disposal depends
on a type parameter, `disposeOnFault` names that `parameter`.
For example, a caller can hold a resource across `work<A>`, consume
it, then call `work<B>`. Only the first selection has to protect
that resource. The report follows this duty through private helpers.

Two views can share a descriptor's saved-word stack even if their
byte ranges are disjoint. A `sharedBank` duty on an application names
a zero-based `position` whose stack must stay unchanged. A duty with
`ifShared` applies only when the caller shares the stack of the
specified input. For example, `position: 2` with `ifShared: 1`
means the method's third argument uses the second input's stack.
For a default or a caller with further selections, `bodyBankWrites`
lists inputs whose stacks the body or its ordinary callees may change.
Compare this list with the exact target's `bankWrites`. The method's aggregate
`bankWrites` can cover more positions than a particular selection.

A scoped callback must keep each captured loan descriptor intact.
For `{"kind":"retained","ifCaptured":0,"position":2}`, capturing
the caller's first input requires retention of the third input in
the selected method. `bodyDescriptorWrites` lists positions where
the body or an ordinary callee lacks that guarantee. A write to
the bytes alone can preserve their descriptor.

A caller can repeat a scalar or pass a word literal where the selected body
preserves the input. If a private helper forwards the second input
to the third method position, the application can report
`{"kind":"readOnly","ifReadOnly":1,"position":2}`. A caller that
needs this input preserved relies on position 2 of the selected target.
`bodyScalarWrites` lists inputs whose scalar values the body's own
instructions or ordinary calls may change. This includes type parameters
that become scalars after substitution. The aggregate `readOnly` set
can be smaller than the set for a concrete call.

At a linked worker, `retained` describes how the native call can pass an
input. A scalar also needs a `readOnly` grant before you can pass a
read-only actual. The [forwarding proof](../../proofs/lean/ViveProofs/Inputs/Scalar/Obligations.lean)
requires this grant at each linked input reached through another procedure.
A private wrapper can still pass a retained word by value. If a linked
scalar lacks a grant for a retained input, the publisher checks the wrapper’s
reads through its calls before advertising them.

Consult `ownerReads` when callers must preserve a live owner through a physical
call. For example, `{"position":0,"withoutDestinations":[1]}` lets the caller
pass a preserved owner in slot 0 if type argument 1 stores no destination
arena. Both indices start at zero. An empty list allows every type argument.
In `via<U,V>(row:Pair<V,U>)`, a helper can borrow `row.left` of type `V`.
A destination in `V` would make that loan writable. One in `U` alone does not.
A phantom argument occupies no storage. Changing the borrowed field can
change the permitted calls even when the declaration stays the same.

With checked layouts and valid substitutions, the [loan proof](../../proofs/lean/ViveProofs/Packages/Loans.lean)
follows a preserved input through written calls. At every shared loan
whose target depends on a type argument, the substituted target stores
no destination arena. The [proof guide](../../proofs/lean/README.md)
describes the assumptions and the boundary with method dispatch.

An explicit `read` inside a generic worker or a private helper can require
this restriction on every call that uses that body. A C driver with
`via visit<U>` also inherits the mandatory reads of `visit` at type `U`. Look for `{"withoutDestinations":1}` in
`requires`, including when the public frame accepts an editable owner.
A `null` index means the loan already reaches a destination in fixed
storage, so no choice of type arguments can satisfy that read. A binding
can select a different worker. Check the selected target’s own requirements.
Compiled workers keep inferred owner permissions even with `--no-summaries`.
Repack older archives that lack these facts with the current compiler.
These permissions leave the declared modes and the rules for repeating an
actual unchanged.

A package pin protects the common grants. The release report separates
a binding’s choices from its caller and default. `bodyOwnerWrites`
lists inputs whose storage the body or its ordinary callees may change,
including any reserved for an edit or a take in a hidden frame.
`bodyOwnerReads` lists additional type conditions for preserving
an input. Check the applications for further duties. The file `api`
query also uses these body fields for ordinary procedures.
For example, `{"kind":"ownerRead","ifReadOnly":0,"position":1}` means that
preserving input 0 also requires the selected worker to preserve input 1.
Without `ifReadOnly`, a declared read needs that position preserved
even when the caller supplies editable storage. An executable read of
that position subsumes any conditions on the caller’s inputs. The selected
target can preserve that position even if another target writes it.
`bodyWithoutDestinations` lists mandatory restrictions imposed by this
body, its executable ordinary callees and its declared callbacks. For a
concrete tuple, combine these restrictions and `bodyConditionalReads`
with the selected workers' requirements. The caller's common `requires`
can include a restriction from a default that an exact binding skips.
An independent read in the caller still applies.
The report can omit a forwarding duty if every choice grants the read
unconditionally.

An application marked `"reachable":false` occurs only on paths outside
the executable call graph. An input check can still consult the selected
worker. If the same method and type tuple occur on an executable path,
the marker is absent. Activating the call can impose the worker’s own
requirements, even when the forwarded positions stay the same.

A caller can execute a method with editable storage. An input check can
visit another call of that method at the same types. If only the second
call requires a read, look for `"reachable":false` on the `ownerRead`
duty itself. For example,
`{"kind":"ownerRead","position":0,"reachable":false,"checkedBy":[[{"storage":1},{"storage":2}]]}`
requests preservation of selected input 0 if both type arguments 1
and 2 store destinations. A `checkedBy` list on the application
describes paths to the selection itself. Each inner list gives the
conditions for one possible path, using the indices of `ifChecked` below.

Checking one input can specialize a worker at an unreachable call.
The worker’s mandatory read may concern a different input, including
private storage. The file API lists those duties in `bodyConditionalReads`.
The release report separates a method’s own duties from its choices.
In a package pin, look for `ifChecked` in `requires`.

For example, `{"withoutDestinations":0,"ifChecked":[{"storage":1},{"storage":2}]}`
can arise when two successive private reads forward to unreachable
calls. Both type arguments 1 and 2 must store destinations for these
checks to require argument 0 to store none. An `input` condition names
a position whose check can reach the worker. A `scalar` condition
names a type argument that must be scalar. Since scalars store no
destinations, Vive omits a row with `scalar` and `withoutDestinations`
on the same argument. The [duties theorem](../../proofs/lean/ViveProofs/Packages/Loans/Arguments.lean)
shows that omitting these rows preserves the permitted substitutions.
An older archive may still contain such a row. The row adds no
requirement when Vive compares it with your pin.

All conditions in one row apply together. An empty list leaves the
check private. The rows describe possible checks. Admission resolves the
actual types and method bindings. An unconditional obligation covers
a checked one for the same argument. A replacement can add conditions
to a checked obligation because fewer substitutions must then satisfy it.
When `withoutDestinations` is `null`, the loan reaches fixed destination
storage. The pin excludes every substitution that triggers the check,
so a replacement can name a type argument under the same or narrower
conditions. The same reasoning applies when a pinned duty excludes
destinations in an argument and a replacement’s checks require
destinations in that argument.

A read of a known scalar can use a permission proved for every choice
of the worker. Changing a private input from `ctx:U` to `ctx:word`
can therefore remove a row for that position. A proved `read ctx:U`
can use the same proof when `U` is a scalar. For an open `U`, a
`storage` condition limits the row to substitutions that store destinations.
The [readCheck theorem](../../proofs/lean/ViveProofs/Inputs/Scalar/Obligations.lean)
derives the scalar preservation obligations for the reused permission.

An owner with no destination storage can also have a permission
that covers every choice. If a private forwarding call leaves the
choice open, Vive uses the actual types to find the selected body.
For example, `read t:Token` can pass through a private generic call
when the binding for `Token` preserves that input. A dormant call
can then have separate `scalar` and `storage` rows for the same input.
A record `Token` with one `word` field satisfies neither condition.
An ordinary generic worker keeps those rows when an unrelated
method binding is added or removed.
An executable call still checks the selected worker’s mandatory reads.
Repack an opaque worker’s archive to publish a new grant or narrower
conditions. The `ownerCheck` theorem rules out direct writes to that input in the
selected worker when the check skips specialization. An opaque
worker must promise the read.
Calls deeper in the forwarding path can need their own checks.

Read checks include unreachable instructions. For example, a
call to `loop<T,cell<U>>` in an unreachable block of `loop<T,U>`
adds a layer of `cell` on each pass. Executable specialization can
still finish. A scalar proof or an owner grant for the whole
declaration can cover a growing call. An owner grant must hold under
the type conditions this body reports. Otherwise the unbounded chain
leaves the input in `bodyScalarWrites` or `bodyOwnerWrites`.

The `ensures` list accounts for all registered overrides. An unsafe override
can keep `workerSafe` out of that list even if the default is safe to spawn.
For a default or a caller that selects a method, `bodyExcludes` lists the
guarantees ruled out by the body and its ordinary calls. Removing
`threadsafe` from a foreign function used only by the default can add
`workerSafe` to this list while leaving `ensures` unchanged.

A generic worker can expose `bodyEffects` when a concrete `effects`
summary is unavailable. Each row gives an effect label and the
input slot and field indices of its resource, or `unknown` when
there is no established input path. These rows cover the body and
ordinary calls up to the next method. They give no order of waits.

A `methods` entry
lists the inherent methods of an exported type, including those available
through a type alias. Importing a helper into the module does not publish
it. Numeric lookup tables report the stored width and values in `cells`.
When a table publishes offsets, moving a value between rows can change
the offsets without changing the sequence of values. If a module re-exports
only the values, clients can still iterate over each row. The report includes
the companion under its checked identity in `referencedTables`.
To inspect the portable and native CRC32 selections, run
`python3 scripts/std_contract.py crc32 native.crc32`.

For an exclusive-slice procedure, effect and permission positions count
the public slots from zero. If the first parameter is an exclusive child
and the second is a lock, an effect on the lock names slot 1.
The worker's private start and count positions are omitted. This
also applies to a method's private implementation and default.
Each available window, split or range form carries the generic obligations
of the checked worker it calls. For example, comparing an integer
parameter against `128` can rule out an `i8` caller of every form.

Review additions as well as changed or missing entries. A new variant case
can make an existing match incomplete. A new method binding can select a
different body. A `selectedCall` requirement depends on the concrete
specialization. Replay [unchanged clients](../../docs/spec/CPU.md#release-checks)
to exercise these choices, template expansion and observable behavior.
Identical reports alone do not establish source compatibility.

## Pin a public promise

Run `./vive package contract DIR --entry MODULE.MEMBER` to see the guarantees inferred for a public member. Omit `--entry` to inspect all members. Save the fields you intend to enforce in `api.json` and set `contract = "api.json"` under `[package]`. For a generic reader, the promise might be

```json
{"module.read": {"requires": [], "ensures": ["isolated", "workerSafe"]}}
```

Here a new generic requirement or the loss of either guarantee fails admission, even if current clients never instantiate the affected type. A replacement can relax requirements or add guarantees. `readOnly` lists scalar positions that accept read-only actuals. Pin [`ownerReads`](#compare-standard-library-releases) to keep storage permissions at every previously allowed substitution. `bankWrites`, `trust` and `effects` set upper bounds. Unknown effects cannot satisfy an empty bound. `frame` pins input slots, loan origins, exit obligations and logical calling conventions.

For a generic procedure, save `bindings` to keep its dispatch choices.
This field records whether a default exists, the exact type tuples,
receivers and receiver families, their associated types and the layouts
those choices expose. It identifies public targets and records declared
bounds by parameter position. Private worker names and bodies stay
private. A generic with only a default can pin the absence of overrides.

For example, `pub import "relay.vive" (Keys_one as first)` exposes just
one method. If its implementation for `word` changes the associated
result from `u8` to `u16`, adding one with `+%` at 255 gives 256 instead
of 0. Save `first.bindings` from `./vive package contract DIR --entry first`
to catch that change. A pin that omits `bindings` leaves those choices open.

An empty refusal result list means the caller gets no additional outputs
on refusal. To require a worker to have no ordinary refusal, pin
`{"serial":{"ensures":["withoutRefusal"]}}` for the
[wrapping counter](../tests/integration/compatibility/1.0/exit_promises.vive).
A checked increment can refuse at the largest word and fails this pin.
A trapping increment satisfies it. Add `"faultFree"` to exclude the fault
as well. Neither promise establishes termination or covers a failed
argument check before entry. In the same example, pinning `confirm.frame`
preserves the returned take even though an edit leaves the same slots live.

For `fn step<T:integer>(x:T):T => x + 1`, changing the operand to 2 preserves the integer requirement because both values fit every carrier. Changing it to 128 excludes `i8`. A stored value must also fit the caller’s interval. If the pinned body stores 3 and 9, the next body can store 5. A checked shift requires a declared width. Wrapping and bit operations also require the full range of the selected width. An integer or floating requirement already permits copying and forgetting that type. Integers are also keys, and every key supports ordering. An ordering projection can admit a record that cannot serve as a key, so changing `T:ord` to `T:key` can exclude callers. If a requirement depends on default selections, the replacement can narrow its use to cases where all of those defaults still apply. The checker rechecks each concrete instance. [Integer contract examples](../tests/integration/packages/import_contracts.py)

In `requires`, the string `"spawn"` means that callers must have worker launch authority. A replacement can remove this requirement. A procedure promised with `"requires":[]` cannot add it. [Authority and each exit](../../surface/spec/SPEC.md#s-effect-001)

In `requires`, `binding.method` names a required method and `binding.types` lists its type arguments. For a conditional requirement, `when` is an array of method applications. The `goal` applies when each listed application selects its default body. A call through two defaults carries both conditions. One application can guard several goals. For example, `n == 128` in a generic integer default requires both an integer and a carrier wide enough for 128.

Each row of `frame.logical.formals` pairs a source label with its declared mode. Pinning `frame` preserves argument names, defaults and permissions even when a worker renames its internal slots or leaves an edited input unchanged. A reexport pins the defining worker’s contract under the name you publish. For an exclusive child slice, `signature` and `contract` count only source slots. The backing store and interval coordinates of the generated worker are private. A pinned call to a child worker keeps the same callee identity and grant positions when you add an unrelated procedure.

Disposing a sealed value inside an ambient callback can make the callback
inadmissible if a private disposer can change floating-point controls.
A `type` pin covers this effect. For `pub opaque record Box<T,U> xs:buffer<T>`,
`"dropClobbersFP":["T"]` means only the argument for `T` can supply it.
An empty list means a fixed component can supply it. The key is absent
if no fixed or argument-dependent disposal declares such an effect.

Pin `type` under a public name to preserve a record or variant’s visible field names and order, the child each selected name refers to, constructor defaults, cases and payloads. An alias reports its parameters and resolved target. The pin follows the layouts reachable through aliases, visible fields and case payloads. `vive package contract --entry Row` reports that shape even if `Row` is a reexport. An opaque record’s private constructor defaults can still change.

For `pub opaque record Total read n:word derive forget zero(n:17)`,
`row:Total := ..0` starts with `row.n` equal to 17. Save `Total.type`
to keep this grant and its readable overrides. Its `emptyValue` lists
field and integer pairs. Private overrides can change.

When callers cannot construct the type, the pin includes its
`permissions`. For example, `pub resource Job<K,V> order rank:K data:V`
reports `{"ord":["K"]}`. A caller can compare two borrowed jobs
whenever `K` supports ordering. Moving the comparison to `data` changes
this promise because it would require `V` to support ordering.
Renaming `rank` keeps it.

The `layout` entry records whether clients can use `sizeof` and `alignof`.
For `pub opaque record Bill<T> tag:u8 data:buffer<T>`, `sizeof<Bill<owner>>()`
returns 32. Changing `tag` to `T` loses support for this query because
`owner` has no inline layout. A saved `Bill.type` rejects the change.
A private edit that keeps the same layout requirements can change the
measured size or alignment.

Suppose `charge` defaults `fee` to 7 and `row` supplies only `amount`. Adding `fee:word=9` to `Row` makes `charge(..row)` select 9. Pinning `Row.type` catches that addition. Pinning `charge.frame` alone preserves the callee's default but leaves the caller's fields free to change.

With `pub type Key<I> = word`, changing `pub fn pick():Key<u8> => 1`
to return `Key<u16>` can change an inferred type argument at a call
even though both results occupy a word. Pin `frame` to preserve
the application in `frame.logical.slotTypes`. This map records
input and result types under their slot names. For a result declared
as `Small` with `type Small = Key<u8>`, pin `referencedTypes` too
to preserve the private alias target. Review existing worker pins
that use parameterized aliases and save the new offers.

For a public `frame State`, use `vive package contract . --entry State`
and pin `type`. Its `slots` show types in storage order. Its `exposed`
map gives each readable label’s slot number, and `states` lists the live
slot numbers in each named state. Changing a state or withdrawing
`expose n` can break a caller using `%State.ready` or `n`.
Private field names may change. The pin includes reachable slot types.

An exported type also brings its public receiver methods. For example,
`pub import keys (Box as Item)` lets a caller use `item.read()?` when
`keys` publishes `Box_read`. Run `vive package contract . --entry Item`.
Save `Item.methods.read` to keep the worker’s promises, including its frame
and referenced types. Saving only `Item.type` leaves those promises open.
A replacement can add methods, require less or provide more guarantees.
The bridge does not need to export `Box_read` as a standalone name.

Pin `codes` to keep a family’s member names, integer assignments and
attribute column types. With `pub codes Kind = First Second`, exchanging
the two names changes `Kind::First` from 0 to 1. A saved `Kind.codes`
rejects that edit. Attribute values can change.
If the provider also declares `pub record Kind fee:word=17 derive copy forget`,
save `Kind.type` to keep the default used by `Kind()`. A shared name
can carry both promises and a `table` promise in any declaration order.
If `Kind` has a code attribute `weight` and a table column `limit`,
save `Kind.codes` for the type of `weight` and the `table` promise
under `Kind::limit` for the type of `limit`.

For `pub bytefields Header 4 tag:u8@0`, `Header.type` keeps the four-byte
extent and the offset and format of `tag`. A packed byte type lists its
field formats and fixed offsets under `packet`. If a private `packed P`
is exposed as `pub type Words = bytes<P>`, pin `Words.type` to cover the
layout of `P` in `referencedTypes`. This catches an endianness change to
a field selected by `xs.key[0]`.

If a public fragment sends `Packet.tag` to a caller's fragment, the
caller can use that path in `bytes.read` or `bytes.write`. The
sender's `template.referencedTypes` includes its private
`bytefields Packet` layout even if the path comes from a default
like `syntax field=Packet.tag`. Moving a two-byte tag from offset 1 to 2 changes
a completed write to a refusal on a three-byte input.
If `static for K in [K,R]` sends `{K}.tag`, check the ordered
`references` on the call in `expansions`, even through a helper.
The same order applies if a helper uses `static for K in rows`
with `syntax rows=[K,R]` and the call keeps that default.
When the list is a public input, review the fields selected by
its default even if some callers supply their own list.
For example, if `static if ready == 1` guards the call, supplying
`1` for `syntax ready=0` can activate both fields while keeping
`rows=[K,R]`. Follow that input through helper arguments and
earlier `static` word bindings when you review the grant. In
`static for (go,K) in [(ready,K),(0,R)]`, only the first row
can activate a field guarded by `static if go == 1`. This still
holds if `ready` is required and a helper tests its own copy of
`go` before passing the field to the callback. If a helper
defaults `syntax rows=[({ready},K),({spare},R)]` instead,
either field can be active when callers can supply both controls.
Review both fields even if `spare` defaults to zero.
With `syntax rows=[({ready},K),(0,R)]`, both tests read zero
when `ready` defaults to zero. An override of `ready` can still
select `K`. Review its layout even if the omitted call writes nothing.
If the list itself is a public input, keep its default while you
review overrides of `ready`. A fixed zero in another row still
disables that row. Supplying a new list gives its cells the
caller’s bindings.
For `static for (a,b) in [(B,which),(A,T)]` sending `{a}_{b}.tag`,
a caller can replace the default `K` for `which` with `R`. Check
the binding of `B_R` in `matchedImports` even if `B_K` and
`A_T` already select both layouts. Redirecting `B_R` can change
the first write without changing the set of layouts. The same
applies when a helper accepts the whole list or copies the joined
name. If a fixed guard permits only the second row, the first
row’s binding does not affect the approval.
For `{which}_B.tag`, an explicit `R` from the caller supplies
the start of the name. Look up `R_B` in that caller’s scope.
With `syntax head=B, syntax tail=K`, `Send(dst,Write,..,R)` can
leave `head` at its default. Review `{head}_{tail}` as the provider’s
`B_R` in that call. If `syntax base=N` comes first and the default
is `head=B_{base}`, `Send(dst,Write,X,..,R)` can select the provider’s
`B_X_R`. If the same input supplies both components, the caller
cannot replace only one of them.
A syntax input can also name a protected column. With
``syntax `post`=A, syntax post_=A, syntax prefix=B`` and
``static for `post` in [C]``, supplying `A,C` for the first
two inputs makes `{prefix}_{post}_{post_}.tag` select the
provider’s `B_A_C`. Review that binding even if the omitted
call selected `B_A_A`.
If the helper uses `static for i,K in rows` and `static if i == 0`,
check the first row’s call and the calls in `static else` for
the remaining rows. If a row supplies `dst` as a layout name,
`{K}.tag` still selects that layout when the helper also takes
a place called `dst`. The place keeps its own binding.
Swapping the imports behind `K` and `R` can reverse two overlapping
writes while leaving the set of layouts unchanged. Review both
suppliers before renewing the template pin. A caller can supply
a hole as a separate argument to the same call. Check its possible
layouts alongside the fixed field paths.

If a fragment defaults to `syntax e=src.Cell[0]`, its `template` entry
includes the selected byte layout in `referencedTypes`. The same applies
to `syntax {T}=Cell` used in `src.{T}[0]`. Changing a private
`type Cell = bytes<u16le>` to `bytes<u16be>` changes that promise.
On bytes `01 02` the read changes from 513 to 258. A declared packet
field, a built-in format or a measurement can hide a layout of the
same name. An untyped receiver can select the layout if the caller
supplies bytes. In a declaration family, each worker's inputs determine
which fields the default selects. For example, a grouped input
`row.data:bytes<P>` uses `P` to resolve `row.data.{T}`.
If `cells(src)?` returns `bytes<P>`, the default
`((if ready then cells(src)? else src).key[0])` also selects `P`'s
`key` when the second arm lends raw bytes.
If a worker stores that result in `saved`, a default such as
`saved.key[0]` selects the packet. The review follows local
declarations, fixed result tuples and `place` aliases. If an inner
branch binds `saved` to raw bytes, `key` can select a layout alias
there. Using the default in both scopes records both selections.

Consider `packed Packet key:u16le` and `type key = bytes<u16be>`.
After `tmp := if n == 0 then b[..] else c.Packet`, the type of `b`
affects `tmp.{T}[0]` with the default `syntax {T}=key` even when
`n` is zero. A `slice<u8>` takes the packet layout from the second
arm. A `view<u8>` keeps its octet view and selects the alias.
With `b` holding `06 02`, the two results are 518 and 1,538. A
fragment that accepts both callers records both layouts. A worker
with a declared input records the selected one. A table row such
as `rows[i].Packet` and a generic procedure with a fixed packet
result also identify the layout.

If a loop column supplies `pick` to another fragment, `src.{pick}[0]`
uses the byte layout visible where the column obtained its name.
The supplied name also starts the field in `src.{pick}_lane[0]`, so
the same file supplies that layout. A literal prefix in
`src.Lane{pick}[0]` makes the field writer's file supply the layout.
These rules apply to reads and writes. Suppose a helper receives
`{pick}_lane` as `key` and declares `static for {key} in [Chosen]`.
In that loop `src.{key}[0]` uses the width and byte order of `Chosen`.
A separate input holding the earlier `{pick}_lane` retains that layout.
The template pin follows the column that supplied the field name
through each helper. For example, nest `static for key in [Late]`
inside `static for {key} in [Early]`. Pass `` `key` `` to a helper's
`syntax ty` for `dst.{ty}[@0] = 513`. With no input named `key`,
the write uses `Early`. Changing the outer list to
`[Early, Extra, key]` selects all three layouts, including the type
named `key` in the file that supplied the cell. Review each width
and byte order in `referencedTypes`. Editing `Late` alone preserves
the pin. The public template also records fields selected inside
the receiving helper’s own loop. Before renewing an older pin,
check imported layouts in the template’s ordered `references`.
With `static for tail in [arly, xtra]`, passing `` E`tail` `` selects
`Early` and `Extra` in the file that wrote the prefix `E`.
Changing either layout requires review. A private `Etail` can still
change without renewing that pin. If the provider declares
`syntax tail=arly` and writes `E{tail}`, your fragment can pass a
quoted key to name the column. Check that its `references` include
both `Early` and `Extra` from the provider before renewing its pin.
A helper with `syntax p, syntax ty=p`
can use `dst.{ty}` for the same field. Omitting `ty` preserves the
selected layout and its supplier.

For `` E`tail` ``, `syntax {tail}=arly` keeps the column private. Declaring
`` syntax `tail`=arly `` lets the caller choose the quoted part of
`` E`tail` ``. The default selects `Early`. Passing `tail` selects
`Etail`. A helper that forwards an open `{tail}` to a field
`dst.E{name}` can read those same layouts. Review all matching
layouts in the file that wrote `E` before renewing the pin.
If a private column supplies `Ex` as `q`, a helper that passes
`{q}tra` selects `Extra` in the column’s file.

This also applies to a catalog such as `` Fee_`Key`::{field} ``.
If a public wrapper fixes the quoted column to `Right` and lets
the caller select `field`, review the members of `Fee_Right`.
Changing a private `Fee_Spare` leaves that pin unchanged.

A caller’s own column can also supply a component. For example,
an imported `Edit` takes `syntax tail=arly, syntax part=i` and
passes `{tail}_{part}` to a helper inside `static for tail in [arly, nd]`.
Here the caller chooses both components.

```vive
static for {`tail`} in [xtra]
  expand Edit(raw,`tail`,k)
```

If the helper writes `dst.E{key}[@0]`, this call selects `Extra_k`
in the helper’s file. Review that layout along with the default
selections `Early_i` and `End_i`. Changing a private `Late_k`
leaves the approval unchanged. A statically false arm contributes
no byte selectors, even if it calls a helper that contains the
write. Suppose that helper omits a cost in a second call. Its
arguments must still bind, so making the cost required invalidates
the call. Changing a private catalog member or type used only to
compute the skipped cost leaves the approval unchanged.
If a public input controls the arm, the caller can select it.
With `syntax gate=0` and `static for gate in [0]`, a caller can
pass `` `gate` `` from `` static for {`gate`} in [1] ``.
Then `static if {gate} == 1` selects the arm. With
`static for count in [{gate}]`, a nested
`static for slot in ..{count}` runs once.
If the public input is named `alias` and the fragment passes
`{alias}` as a helper’s `gate`, even `static if gate == 1`
inside that helper’s `static for gate in [0]` can select a write.
The public fragment can also take `syntax gate=0` and pass `{gate}`.
A caller can pass `` `other` `` from `` static for {`other`} in [1] ``
to select that write. This also works when the caller defines the
forwarding fragment and the imported fragment contains the guard.

The parameter and column can have different names. If `Edit` takes
`syntax name=i` and uses `` F_{`U`} `` inside `static for U in [i,j]`,
passing `U` from `` static for `U` in [k] `` selects `F_k`.
The input supplies a spelling even if the body never mentions `name`.
If the helper loops over `[0,1]` and writes
`` dst.F_{({`U`}+1)}[@0] ``, passing `U` from
`` static for `U` in [2] `` selects `F_3`.
Review the possible decimal suffixes, including `F_3`.
For a leading quoted input in `` `name`_F ``, review the default
and any private column the caller can select. Passing `{U}` can
select `i_F` and `j_F` from `static for {U} in [i,j]`.

A worker can use the caller’s protected column through a helper.
Suppose `Build` forwards its arguments to `Step`, which takes
`syntax key, syntax item, syntax choose`. Inside
`static for key in [left]`, the helper stores workers of types
`Read_{key}<item>` and `choose<Width_{key}>`.

```vive
static for {`left`} in [first]
  expand Build(dst,`left`,u8,Pick)
```

This call selects `Read_first<u8>` and `Pick<Width_first>`.
Review `Read_first` and `Width_first` in the helper’s file.
The caller supplies `Pick`. An edit to either selected declaration
in the helper changes the template approval. If the call is inside
a statically false arm, the helper still binds the arguments.
Review skips the stored workers’ method signatures and type arguments.

An argument can fill part of a selector. With public `syntax key=left`
and `static for (stem,side) in [(A,key)]`, a call passing `{stem}_{side}`
can select `A_left` by default or `A_right` when the caller supplies
`right`. A template pin for a helper that reads the domain maximum
tracks both bounds. Editing `B_right` leaves that pin unchanged.

If you pass `[A_{side}]` to an imported fragment, the list keeps
the choices for `side` from your call. Even if a helper binds its
own `side` before reading the list, the pin tracks your `A_left`
and `A_right`. Changing a helper's private `A_left` has no effect.
For a write to `data.Lane{item}[0]` inside `static for item in items`,
the same supplied list can select the writer's `LaneA_left` and
`LaneA_right`. The fixed `A_` in the list excludes `LaneB_left`.

You can also pass `{Slot}_{side}` or `[{Slot}_{side}]` before binding
`{Slot}`. Suppose an imported fragment then binds `{Slot}` in
`[A,other]` and uses the name to read or write bytes. If you passed
`A` for `other` and `side` is `left`, the first row selects the
fragment's `A_left` and the second selects yours. The pin tracks both
layouts, including the choices for `side` in each file.
Using `` [`A`,other] `` also selects the fragment's `A_left` in
the first row. If the list goes to another helper, the composed name
stays in one cell. A type or byte layout read there keeps its supplier.

Suppose a provider binds `stem` from `` [`A`] `` and passes
`{stem}_left` to a helper you choose. The provider’s pin includes
its `A_left` layout. If the operand names a worker, look for its
heading in `offeredWorkers`. A worker input can also use the
completed name to select a type from `signature:`.

A loop can bind `{part}` from `[Unused]` while a nested loop
binds `suffix` from `[part]`. With `syntax part=Page`, a provider
offering `Tally_{suffix}` includes `Tally_Page` in `offeredWorkers`.
With `syntax {part}=Page` and a bare column `part`, look for
`Rank_Page` in `roles.named` if the provider offers `Rank_{part}`
and declares that worker input in `signature:`.

Suppose `syntax post=Page,syntax pre=Cover` are inputs. Loops over
`title in [pre]` and `part in [post]` give `{title}_{part}` the
default name `Cover_Page`. Pass `Fold` for `post` to select
`Cover_Fold`. The provider can bind `layout` in `[{title}_{part}]`
and pass `{layout}` through a private helper to your callback.
Its pin still includes both layouts. The same holds if you add
`syntax rows=[(pre,post)]` after the two inputs. A helper can
take `rows` and expand `{title}_{part}` for `(title,part) in rows`.
Leaving `rows` at its default still lets you override `post`.

A named static table with a cell `Page` supplies that name even
when the template has an input `syntax Page=Edge`. For a helper
in another file, passing the table selects `Page` where you
supplied it. Letting the helper choose its own table by default
selects `Page` in the helper’s file.

An item can supply just part of a type name. If you pass `[Lane]`,
a helper that reads `{item}_Width.bit_width` selects your `Lane_Width`.
It selects its own `Width_Lane` with `Width_{item}.bit_width` or
with `{part}_{item}.bit_width` inside `static for part in [Width]`.
You need no type named `Lane`. The pin follows the completed name for properties
such as `bit_width` and `extent`. Reading a field of a local record with
that name leaves the unrelated type out of the pin.

If callers supply `syntax choices`, a loop over `(left,right) in choices`
can read `Lane_{left}_{right}.bit_width` even without a default row.
Review the matching `Lane_` types in the file that wrote the prefix.
The same choices are available with `syntax choices=[]` or
`syntax choices=[(A,N)]`. Suppose a private helper defaults
`prior=left` and its only read in that loop is
`Lane_{left}_{prior}.bit_width`. If the call omits `prior`, both parts
come from `left`. The review includes `Lane_B_B` and skips `Lane_B_A`.
You can pass `Lane_{left}_{prior}` to a helper that reads its
`.bit_width`, or pass the width as syntax to a helper that uses it
in an expression. Both keep the same choices through further calls.
A helper that forwards the completed name to your callback can offer
`Lane_B_B` even if the public list defaults to `[]`. Offering
`(sizeof<Lane_{left}_{prior}>() +% Known.bit_width)` also includes
`Known`, with the same pair of columns for the size query.
If the operand is `Lane_{left}_{prior}.bit_width+%Known.bit_width`,
the callback still receives both names.
The same selection follows a list such as `(dst,Lane_{left}_{prior})`
if the relay accepts `syntax args` and calls `expand send args`.
In `(left,_)`, the discarded column binds no name. The underscore
between `{left}` and `{prior}` stays literal.
If the helper always receives a literal `[]`, the loop selects no types.
A syntax operand ignored by the body and its defaults adds no type.
Wrapping `static for k in [Local_A]` and `dst = {k}.bit_width`
in a static guard still leaves the whole private label `Local_A`
out of the pin.
A guard can select the use. For example,
if a helper takes `` syntax `enabled` `` and also loops over
`enabled in [true,false]`, `static if {enabled}` takes the first
row even when the quoted input is false. To test the quoted input,
use `` static if {`enabled`} ``.

Inside a loop over `k`, `Local_{k}.bit_width` can select a type
before `Local_{k} := State(3)` and read a field afterwards.
The pin includes the earlier type selection. A place local to an
`if` arm also leaves a type read in the other arm visible.

With `syntax a=A, syntax rows=[(a,M)]`, a helper reading
`{left}_{right}.bit_width` can select the provider's `A_M` by
default. Replacing the whole list with `[(A,N)]` selects your
`A_N`. If the provider instead writes `[(A,b)]`, passing `N`
for `b` can select the provider's `A_N`. Review the selected names in
`referencedTypes` before replacing an older approval for the fragment.

If the helper makes `[(item,Book),(Lane,Extra)]` and your `item`
is `Lane`, `{stem}_{part}.bit_width` in a loop over `(stem,part)`
reads your `Lane_Book` and the helper's `Lane_Extra`. Your own
`Lane_Extra` stays out of the pin. Suppose the helper also loops
over `key in [stem,Edge]` and uses `{key}_{part}`. The pin also
includes the helper's `Edge_Book` and `Edge_Extra`.

A template approval covers the names the provider selects. Suppose package
`shelf` declares `bytefields Three_Book 7 tag:u8@0`. Its public
fragment `Give(place dst,syntax write)` calls `expand write(dst,Three)`.
Only the consumer knows what `write` does. For example, `shop` can
[reexport `Give` and select a helper](../tests/integration/packages/import_contracts.py).

```vive
pub import shelf (Give)
bytefields Three_Book 9 tag:u8@0
fragment Write(place dst,syntax name)
  dst.u8[{name}_Book.extent] = 71
pub fragment Store(place dst)
  expand Give(dst,Write)
```

The first part, `Three`, comes from `shelf`, so the write uses
byte offset 7 even though `shop` declares size 9. Changing the size
in `shelf` to 4 moves the write to offset 4. An approval for
`Give` alone allows that change because `shop` supplied the suffix.
It does not promise unchanged consumer behavior.

To cover this write, run `./vive package contract shop --entry Store`.
Check the size under `Store.template.referencedTypes` and save the
template. Or have `Give` pass `Three_Book` and have `Write` read
`{name}.extent`. Then approving `Give` covers the layout, including
when the name is a default or `Give` is reexported. Either approval rejects
the size change. Review the new offset before renewing the approval.

Suppose `expand Choose(data,{Beta})` passes a layout to `syntax {T}`.
A loop binding `{Beta}` inside `Choose` leaves that layout in place.
A loop binding `{T}` there selects its own cell. The pin follows the
selected layout whether `Choose` writes `data.{T}[0]` itself or passes
`{T}` to a helper that writes the field.

Write the operators in the helper. For example, if `Read` computes
`value +% {stem}{slot}.bit_width` and receives `Shape,2`,
the promise includes the `Shape2` layout. A whole syntax operand
can also carry `value+%Shape2.bit_width`. Preserve the selected
type in a supplied constructor or layout query. Keep that layout when the property initializes a static word or
selects a representation such as `Shape2.max.bits`. In
`Shape2<Item2>.from_bits(65537)`, supplying only `Item2` reviews
its type. Supplying the entire target also reviews `Shape2`.
If a column or a live place shadows a forwarded name, the
promise follows the column or place. For example, pass `Local_A`
as `name` to a helper with `syntax saved={name}`. Inside
`static for name in inputs`, `{name}.bit_width` reads the
column. `{saved}.bit_width` still selects `Local_A`.
A forwarding range can pass the index while retaining
a default name from the provider. Supplying the whole name explicitly
can select a declaration in the caller. A type name computed from
`nameof` belongs to the fragment that captures it as a static value.
The promise keeps the target of each imported spelling in the operand.
A static name can also select a catalog. When `{book}::Tax`
uses a captured `Sale`, it reads the capturing module’s price.
If two static inputs capture one word, the promise keeps them paired
across calls. For `Frame{a}::Tax{b}`, capturing the same input for
`a` and `b` excludes prices like `Frame1::Tax2`. Independent
inputs can select that price.
A protected caller column can enable a guarded operand even if a
default with the same name skips the arm. Review the types it can
supply inside that arm.
Inspect and renew earlier approvals that omitted a selected declaration.

A literal field used only in the private body stays
private. If an earlier [template promise](../tests/integration/packages/import_contracts.py)
omits a selected layout, inspect `vive package contract DIR --entry Read`
and update the saved `Read.template` after reviewing the byte order.

For a public numeric table, pin `table` under the scalar name or
each column you read. For example, after `pub import prices (Amounts as Totals)`,
`vive package contract . --entry 'Totals::rate'` describes the
type of `Totals::rate[i]`. A row table also reports its offsets
table and the type of its offsets. These pins allow cell values
to change and the provider to add other columns.

For a static table, `table` records `columns` and `length`. A loop
such as `static for key weight in Fields` needs two columns and
iterates once per row. Pin `Fields.table` to preserve both counts
while allowing the values in the rows to change.

If only `price` is exported, a client can still pass its result to `charge(..row)`. Renaming the returned record’s `amount` field breaks that call. The procedure’s `referencedTypes` lists types reachable from slots whose type has no public name in this package. Pin this field to preserve those layouts. A later reexport of the type gives it a separate `type` row and keeps the earlier procedure pin valid.

Pin `signature` to keep a public input group, such as `pub signature Quantity(..Defaults)`. If a private group supplies `fee:word=7`, a change to that default can silently change every caller that omits the argument. Use the public name `Quantity` to inspect and pin it. A fragment with the same name has its own `template` field.

Pin `template` under an exported fragment or declaration family name to preserve its reviewed parameters, defaults, selections, block control and caller exits. For example, `vive package contract DIR --entry Set` follows a reexport of `SetFee as Set`. It can catch a change to a private catalog value that supplies the fee through a nested expansion. The compiler reads the defining scope in both source and packed packages. The row lists captured type shapes and resolved aliases in `referencedTypes`. It keeps captured layouts in `referencedFrames` and generated layouts in `frames`. Narrowing a private alias from `u16` to `u8` can break callers of a generated procedure even if its parameter still reads `n:Width`. The pin covers the reported facts. It does not prove that every expansion still behaves the same.

For `family Inspect(Name,tag=A,items=[H_{tag}])`, check the symbolic
row in `selections`. If the loop uses the item as a parameter type,
`referencedTypes` includes the shapes a caller can select by changing
`tag`. For a cell such as `Lane_{tag}[2]`, inspect the element types
`Lane_A` and `Lane_B`. An unused column does not pin those types.

A private fragment can receive a column name as a syntax input.
When the fragment calls a helper with a literal name such as
`first`, an earlier column can make `first` select another cell.
For a call with fixed inputs, inspect `constants` and `references`
in the helper’s expansion. If the argument is quoted, check how
the helper uses it. A whole `` `first` `` can remain protected while
`Lane_{key}` selects `Lane_third` in the enclosing row. Look up
that type in the template’s `referencedTypes`. If the same helper
reads `key::N`, check `first::N` from the file that supplied
`first` and `Lane_third` from the file that wrote `Lane_`.
With `syntax next=key`, `Lane_{next}` can still select `Lane_third`.
With `syntax next={key}`, the same use can select `Lane_first`.
Check `first::N` in both cases. If the helper with `next={key}`
passes `{next}` to another helper, its receiver can select
`third::N` and `Lane_third`. Check the selections at **each**
call, including any reads before the argument was forwarded.
For example, `Step(dst,next)` and `Step(dst,{next})` can select
different layouts when `Step` forwards a syntax default. Check the
layout selected through each call.
Follow a copy through later defaults that use it. If the helper never
reads or forwards `next`, adding `syntax next={key}` leaves
`key::N` bound to the original catalog. The same holds when
`next` appears only in a branch that cannot run.
A `..` argument can forward the original name. Even when the public caller can
override the name, a receiver with `syntax leaf=key` can select
`third::N` through `{key}::N` and `Lane_third` through `Lane_{leaf}`.
If the helper only reads `{key}`, follow that cell in its supplying
module. A slice such as `data[..]` does not forward `key`.
With `syntax args=..`, `expand Jump(args)` forwards the same inputs
as `expand Jump(..)`. Copying this default keeps the supplying scope.
If the expression also reads `key::N`, check `first::N` and
`third::N` separately. Editing either can change its result.
Suppose the default call selects `Lane_left` and another public
argument selects `Lane_third` through `Lane_{key}`. Check both
layouts inside an unrelated loop such as `static for i in [left]`.
If the loop binds `{key}` to `left`, that use selects only
`Lane_left`.
Both inputs can matter in one name. For `Lane_{i}_{key}` with
`i` fixed to `left`, look for `Lane_left_left` and
`Lane_left_third`. If a helper receives a syntax list and uses
one cell to complete the name, check the layout selected by that
cell as well.
Evaluate a fixed suffix for each choice. If `index` is always zero,
`Lane_{key}_{(index+1)}` selects a name ending in `_1`.
A helper can get that zero from a fixed code member such as
`Bias::N`. Editing `Lane_third_2` cannot change that read. If
the caller can supply one in place of the default, the pin covers
`Lane_third_2` as well. These rules also apply to a domain
conversion such as `Charge_{(index+1)}(n)`.
The argument can select a member in a private catalog. For example,
with `codes West = Low=2 High=3`, passing `West::{part}` to a
helper as `k` selects `Lane_3` or `Lane_4` in
`sizeof<Lane_{(k+1)}>()`. A protected caller column can change
`part` even when the helper gets the selector from an omitted
default. Review includes the selected members and both layouts.
A guard can choose between catalogs with different labels. Suppose
a fragment forwards `(book,slot)` from `[(West,0),(East,1)]` and the
helper reads `{book}::{part}` only when `{slot} == {on}`. With
`on=1`, a protected caller column can supply a label found only in
`East`. Check that member and any layout its value selects. With
`on=0`, check the corresponding choices in `West`.
For `West::{part}.mask` or an unsigned column such as
`West::{part}.fee`, the mask or cell value supplies `k`.
If you pass `West::{part}` for a helper’s `syntax member`, review
`West::High.mask` for `part=High` when the helper uses `{member}.mask`.
The supplier stays the same through a static word, a copied column
or a guard. Another `West` in the helper cannot supply that bit.
If `part` must name a statement column, changing the member in
`West::{part}.fee` selects another fee. Editing an unread `.cost`
leaves the pin unchanged, even when several helpers forward the
column under other names. An unrestricted syntax argument can supply
a wider expression. Review then includes any other member fields that
expression can select. A column that binds a separate protected
name leaves the plain argument unrestricted.
Parentheses preserve that selection. Supplying `(West::High)`
in place of the default fixes the read at `Lane_4`. If the caller
supplies the catalog itself, its values can reach other layouts.
If no row selects a private code or layout, editing it leaves this
pin unchanged.

The same choices apply inside the fragment body. For example, a
protected caller column can supply `Low` to
`sizeof<Lane_{(West::{part}.fee+1)}>()` in a private iteration.
If that fee is 2, changing it or `Lane_3` requires another review.
This also applies if an outer fragment forwards `{part}` to the
helper. The caller can use a different column name to supply `Low`
even when the helper iterates over a column named `part`.

Passing a syntax amount through another helper preserves its grouping
and each catalog’s scope. With `West::Low = 2` and a use of
`Lane_{(k*2)}`, the argument `West::Low+1` selects `Lane_4`.
Grouping the argument as `(West::Low+1)` selects `Lane_6`.
Two fields of the same selected member use the same label in the
receiving layout. If the same label selects from two private catalogs,
only their common labels can supply both values. Two independent label
inputs can select different members, even if their defaults match.
A default can name a private iteration column `Low`. If that column
supplies `High`, passing the bare argument `Low` can select `High`
in the helper. Another input can still supply a protected field
such as `mask` in that call. Writing `West::Low.fee` fixes the member
on that read.
A protected column can supply `High.mask` or `Low.fee` to
`West::{Part}`. If the amount uses `{Part}` twice, both reads
use the same member and suffix. `West::{Part}.fee` takes a label
from the column and selects its written field. Quoting the column
name preserves that choice when the helper receives the amount.
The column carries a label or a dotted path. A free syntax input
can also supply `*.len` to select the catalog’s length.

When a caller can supply the column name, review the helper’s expansion
for the cells each argument can select. For example, a call through
`syntax X=third` can reach a different private fee if the caller
supplies `first`. An omitted `syntax X={seed}` can take its name from
the caller’s `seed`. A name from the caller’s enclosing column
can also select a private cell. For example, a protected column
`` static for {`T`} in [m] `` can supply a helper’s `{key}` through
`` {`T`} ``. If the helper uses `Book_{key}::Value`, check the
price of `Book_m::Value` in the file that supplies `Book_`. When
another column replaces `m`, check the replacement's price.

For example, a client can supply `` `Key` `` as `alias`. If
`expand Inner(dst,{alias},Left)` gives that name to `syntax Key`,
`static for Key in [Left]` can supply the cell in `` [`Key`] ``
or a helper’s default `` syntax items=[{`Key`}] ``. With `Left`
as the member, `word({cell}_Pos::{field})` reads `Left_Pos::Left`.
Check its value in the helper’s `constants`, including expansions
under `selections` for omitted inputs, before renewing an older approval.

A list can supply several parts of one name. Suppose the helper loops
over `(p,q,r)` and reads `{p}_{q}_{r}::{member}`. Two cells can select
`Left` and `Blue` from the same caller row while `r` comes from
another public argument. A caller that supplies `Green` and `Last`
can then read `Left_Blue_Green::Last`. Compare that helper’s
`constants` before renewing an older approval. Its list can use
parenthesized or space-separated cells.

If the helper reads `{p}_{q}::{q}`, the `Left, Blue` pair selects
`Left_Blue::Blue`. Changing `Left_Blue::Last` leaves approval
unchanged. With a fixed false guard, even changing `Blue` leaves
approval unchanged. A helper that indexes `Add_{p}_{q}[0]` in that
arm reports the table’s value type only when the arm can run. The
same rule applies if that arm calls a helper whose omitted argument
reads the table or the joined member. Even if you pass `0` for `flag`,
`static for flag in [1]` still enables `static if flag == 1`.
A word bound as `static prior := flag` before that loop keeps its
earlier value. Callers can also override a public static argument
whose default disables the arm.

If a public fragment forwards `syntax rows=[(0,Green)]` to a helper
that loops over `(flag,tag)`, a caller supplying `[(1,Blue)]` can
enable `static if flag == 1` and select `Fee_Blue::At` from
`Fee_{tag}::At`. Check that price in the helper’s `constants` before
renewing the approval. The same choice is available when the caller
supplies one tuple in `[(0,Green),{row}]`.
A caller who replaces a whole collection can also supply the second
row for `static if index == 1` when the default has only one row.
Replacing only `{row}` in `[(0,Green),{row}]` preserves both
ordinals. A helper's `static if index == 2` cannot select a layout
from that list, whether the arm uses `sizeof` directly or expands
a fragment that reads the layout. A whole collection can supply a third row even
through another helper. With a `syntax pairs` input, both `in pairs`
and `in {pairs}` read the supplied collection. A helper can also
read a protected input `` syntax `pairs` `` as `` in {`pairs`} ``.
Without another binding for `pairs`, `in {pairs}` reads that same
protected collection.

If the default is a static table with rows `A` and `B`, a caller
can supply `[B,A]`. At `index == 1`, `sizeof<Size_{key}>()` reads
`Size_B` with the default and `Size_A` with that override. Check
both layouts before renewing the approval. With
`sizeof<{key}_Size>()`, the leading label determines the supplying
file. The default reads the provider's `B_Size`, while the override
reads the caller's `A_Size`. If the helper supplies `leader` in
`static for leader in [Size]`, the prefix in `{leader}_{key}`
comes from the helper. Both `Size_A` and `Size_B` belong in the
approval.

An [imported worker](../tests/integration/compatibility/1.0/worker_defaults.vive)
can take its parameter type, edit permission and field selection from
the fragment's defining file. Look under `roles` in the template or
its helper's expansion to review those settings. If a fragment
passes `lane` to a helper that the caller selects, the helper can
use it to name a worker input. Review the settings for `lane` even
if the fragment leaves the input list to the helper. A whole heading
such as `syntax intro=fn(lane):word` can inherit them too.
With a fixed syntax input, a fragment can bind `key` to `left`
and `{key}` to `right` in separate rows. If it passes `{key}` to
a helper that uses `Read_{tag}`, look for `Read_right` alone
under `methods`.
A helper can select a role from a list, static table or code family.
For `syntax tag=a, syntax keys=[lane_{tag}]`, check the settings of
other matching names such as `lane_b` if callers can supply `b`.
The file that wrote `lane_` supplies those settings, even when the
helper declares its own `lane_b`. This also applies when an
intermediate helper declares `` syntax `tag` `` and forwards
`lane_{tag}`. A caller passing a public input named `key` can
select `lane_b` by supplying `b` for `key`.
In `static for part in Keys`, a fragment can pass the selected name
to a caller's helper with `expand job(dst,part)`. Check `roles` for
the names in that column. Passing `[part]` or `fn({part}):word`
keeps the same settings.
With `static for {part} in [lane]`, passing `{part}` selects
`lane`. Passing `part` uses the earlier input named `part` if
present, or the literal role `part`. A helper that receives this
argument as `syntax key` can use it in `fn({key})` or a loop
over `[key]`. Check the settings in the file that supplied the
chosen name. Both uses keep that binding.
Inside a complete heading, `fn(part):word` declares a role named
`part`. If an earlier syntax input supplies that name, check its
settings. Otherwise check the role declared in the issuing file.
To select the column, supply `fn({part}):word` inside the loop.
When `syntax part=prior` supplies the name of a bare
`static for part in [lane]` column, both `fn(part):word` and
`fn({part}):word` supplied inside that loop read `lane`. The same
holds when the provider writes `` syntax part=`prior` ``.
If the input and column names are both quoted, as in
`` syntax `part`=prior `` and `` static for `part` in [lane] ``,
`{part}` keeps `prior`. Both `` `part` `` and `` {`part`} ``
in a heading supplied inside the loop use `lane`.
Review both settings if the heading uses both roles.

If a private input `part` receives `base` and names two successive
columns over `[first]` and `[lane]`, an inner `fn({base}):word`
offers `lane`. An input default `fn({part}):word` bound before those
columns offers `base`. A default `` fn(`part`):word `` reads the
provider’s literal `part` even when a later row binds `` `part` ``.
With `[first,lane]` in the inner column, review both roles’ types,
edit permissions and fields even when the consumer supplies the worker.
If a provider supplies `lane` to a helper in another module, changing
that provider’s edit from `lane.bb` to `lane.aa` requires new approval.
The same rule applies if that helper passes its selection to a
private relay as `slot` and the relay offers `fn({slot}):word`
to the consumer. When the provider fixes every input leading to
`slot`, the helper’s unused `lane` can change without affecting
approval. This holds when the relay supplies the heading by default
or passes it through another helper. With `[{supplied},lane]`, where
`supplied` brings in the first module’s `lane` and the second cell
names the helper’s own `lane`, review both declarations. If a
static condition selects one row, review the declaration for that
row. An unused public input does not change the selection.
If a helper supplies `small` for mode 0 and `large` for mode 1,
each call records its own choice. Changing `small` leaves a
grant for an export that calls only mode 1 intact.

For a supplied heading such as `fn(pre_{slot}):word`, suppose
the receiving module sets `{slot}` to `q` and declares
`signature edit: pre_q.bb.work:Holder`. If the file that wrote
`pre_` has neither a `pre_q` role nor a default type, the receiver
supplies the role. Review the receiver's public fragment to pin
`bb.work`. A third module that imports this fragment keeps the
same edit even if it declares its own `pre_q`. If the supplier
declares `pre_q`, its settings take precedence.

A sender that captures `place dst` can also supply `fn(dst):word`.
Review the worker role named `dst` in the same order. The role
uses the authored name even though the captured place has a
private identity inside the expansion.

In `fn(val tag_{slot}:u8,pre_{slot}):word`, the first input has a
written type. Review the second input’s `pre_q` role. The spelling
`fn(val tag_{slot}:u8 pre_{slot}):word` has the same two inputs.
The role for `pre_q` still applies if a column supplies `val`.
If `static for ({mode},{slot}) in [({how},q)]` draws `how`
from a public syntax input, the approval follows `pre_q` for
`fn({mode} tag_{slot},pre_{slot}):word`. The unknown mode leaves
`slot` fixed at `q`. A declaration of `pre_r` stays private.

A helper can accept the parenthesized input list with
`fn {inputs}:word`. If the issuer passes `(left right)` or
`(left,right)`, review the inherited types of both names.
In `(left right:u16)`, the written type covers both names.
In `(&left right:u16)`, the loan uses the declared type of `left`.
Only `right` takes the written type. If one input supplies `&` and
another supplies the name, review the role where the name came from.
A list can mix inputs from different files. For example, if the
issuer passes `({row} tag:u8)` and another file supplied
`rows[0](size)` for `row`, review `rows` in that file. The
`(size)` after the index opens the selected element.

A helper can accept a whole worker input with `fn({arg}):word`.
If a fragment passes `owner.size` or `owner(size)` for `arg`,
review the role of `owner` in the supplying file. The opening
`owner(size)` also closes the group in `fn({arg} tag:u8):word`,
so that `u8` applies to `tag` alone. With
`count=Limit::Max`, check the role of `count` and the value of
`Limit::Max`. In `count:u16=Limit::Max`, the written type supplies
the width. `Max` names a catalog member. A signature role with
that name stays private unless another input selects it.
In `{base}[{index}].size`, check the role in the file that supplied
`base`. If `index` came from `At::first` in another file, check
that catalog member where the index was supplied. A helper can
pass `{base}[{index}]` to another helper as `row`. Opening
`{row}.size` there keeps the same role. Opening
`{row}.cells[At::first].size` also reviews the second index in
the file that supplied `At::first`. In
`fn(rows[0].size tag:u8):word`, the index completes the first
group, so `rows` keeps its declared role. A call skipped by a
fixed static condition adds no role or default value from its
forwarded worker input.

In `fn(owner(size) tag:u8):word`, the opening of `size` completes
the first group. The second input alone has type `u8`. Review
the declared type of `owner`. In `fn(owner(size) view tag):word`,
review both `owner` and `tag`. The mode `view` requests no type
of its own.

For `fn(rows[which](size),which:word):word`, declare the type of
`rows` in the supplying file. The worker opens `size` on the element
selected by its own `which` input. Omitting `which` from the heading
doesn’t grant access to an unpassed caller place of that name.

An ordinary `syntax slot` can leave the protected hole in
`` fn(pre_{`slot`}):word `` open. A caller’s
`` static for `slot` in [lane] `` then selects the supplier’s
`pre_lane` role. The provider approval covers the matching
declared names while the hole remains open.

Suppose the sender declares `pre_r` and the receiving worker’s
module declares both `pre_q` and `pre_r`. A caller’s column
`` static for `slot` in [q,r] `` then uses the receiver’s
`pre_q` and the sender’s `pre_r`. Changing the receiver’s
`pre_r` leaves this approval intact. A default type in the
sender also takes precedence over the receiver’s settings.

A caller can supply `q` or `r` through a fragment with no type
settings. With `fn(pre_{slot}):word`, review keeps the prefix and
checks who supplies each matching role, even if `slot` defaults to
`q`. In `static if i == j && ({enabled} == 1)`, unequal fixed
indexes rule out the worker for every caller. Without the group
around the comparison, a syntax input such as `false||1` can
change the surrounding test. Review includes the newly reachable
roles. Two private words that both test `{enabled} == 1` cannot
satisfy `live && !stopped`. Reading an independent input for
`stopped` lets the caller enable the worker even if both inputs
have the same default.

The receiver can also declare `syntax keys` and select rows with
`static for {slot} in keys`. If the caller supplies `[q,r]` and
the sender supplies `fn(pre_{slot}):word`, the same two roles
apply. Approval covers their settings before a caller chooses a list.
A nested `static for {kind} in [one]` still fixes `tag_{kind}` at
`tag_one` in `fn(tag_{kind},pre_{slot}):word`. Changing an
unused `tag_two` declaration leaves that approval intact.

If the receiver also declares `syntax kind=info`, it can name
that inner column `info`. A caller’s `static for kind in [two]`
then supplies `{kind}` in the heading and selects `tag_two`.
Review includes that declaration too. If a private helper declares
`syntax kind` and the receiver passes the literal `kind`, the column
keeps its name and selects only `tag_one`.

Forwarding a whole syntax operand preserves its supplier. Suppose
a helper issues `fn({role}):word` and also passes its inputs to
`expand Ignore(..)`. If `Ignore` never uses `role`, that call
adds no role settings. In `fn(pre_{role}):word`, a caller can
still supply `spare` and select the helper’s `pre_spare`.

In `fn(val tag_{slot} other:u8,edit pre_{slot}.bb.work:Holder):word`,
both `tag_q` and `other` have the written type `u8`. The last
input explicitly selects `bb.work` for editing. Changing the
signature defaults for any of these three inputs leaves the
heading’s approval intact.

A caller can also pass `{Open}` to a separate syntax input such
as `` syntax `key` ``. Inside `static for {Open} in [lane]`,
`` fn({`key`}):word `` then uses `lane` from the file that
supplied the cell. A helper can receive the same selection through
a bare, quoted or braced input. Changing which field `lane` opens
or whether the worker may edit it requires a new template approval.
A fixed hole leaves unrelated roles private.
With `` syntax {`key`}=Other ``, bind `key` over `[part]` and
`{key}` over `[spare]` in nested loops. Pass `` `key` `` as a
helper’s `role` input. Its `fn({role}):word` reads `part`.
Changing `part` requires approval. The unused `spare` stays private.
The caller can also name the column. Pass `` `role` `` to
`syntax name` and bind `static for {name} in [lane]`.
The heading `` fn({`role`}):word `` now reads `lane`. Review
its settings even when a private helper receives the separate
operand `` `role` `` and supplies the heading.
If that row comes from `syntax rows=[first]` and another file
supplies `lane` for `first`, review that file’s `lane` settings.
The helper’s own `lane` settings can differ.
The caller’s choice can affect a later cell. Nest
`static for key in [lane]` inside `static for key in [first]`
and pass `fn(key):word` to a helper. With `syntax key=base`,
the default selects `lane`. Passing `lane` for `key` gives the
outer column that name, so the inner bare cell now reads `first`.
Changing either role’s edit permission or opened field requires
new approval.
A `static if` between the loops leaves both columns in scope.
When its condition is fixed, check the heading offered by the
selected arm. Settings used only in the other arm stay private.
For `static for idx,key in [first,lane]`, a heading offered under
`static if idx == 1` uses only the second row. If you declare a
separate `syntax {idx}`, then `static if {idx} == 1` tests that
input. Even with a numeric default such as `syntax idx=2`, the
caller can supply the name `idx` and a second input `{key}`.
A default `fn({key}):word` offered at `idx == 1` then reads
`lane`. Review its settings.
If the guard reads `{idx}`, the caller can pass `` `choice` ``
inside `` static for {`choice`} in [1] ``. The hole reads `1` on
both rows, so review `first` as well.
With a quoted input `` syntax `idx` `` and a bare ordinal `idx`,
`{idx}` reads the ordinal. Write `` {`idx`} `` to select the input.
Now let `{idx}` name an ordinal in a two-row loop with no `idx`
input. When the caller passes `{idx}` for `syntax choice`, an
inner `static for choice in [1]` supplies `1` to both rows.
Both can satisfy `{idx} == 1` or `{idx}0 == 10`. Neither can
satisfy `{idx} == 2`. Passing `gate` for `choice` at a private
call keeps only the second row for `{idx} == 1`. With
`expand Work(dst,apply,{key},{apply})`, the receiving fragment’s
name also supplies `choice`. Choosing `idx` can enable the first row.

An enclosing caller row can supply a different value. Suppose
the caller binds `{idx}` to `2` and passes `idx` as `choice`.
Let `syntax choice` name the inner column of
`static for idx,key in [first,left]`. Writing
`static for choice in [1]` exposes the caller’s `{idx}`.
The test `{idx} == 2` then selects both rows. Writing
`static for {choice} in [1]` leaves both rows inactive. Changing
the declaration to `syntax {choice}` enables both again.

A caller can override `syntax flag=0` to enable a call to `Pick`
while leaving its private `static index=1` in effect. If row 0
receives `lane` from the caller and row 1 spells `lane` in
`Pick`, only the settings for `Pick`’s `lane` affect this approval.
For `fn({key}_{kind}):word`, apply the conditions before
joining the names. With `[other,spare]`, `[b,a]` and `i == j`,
review `other_b` and `spare_a`. Editing `spare_b` leaves the
approval unchanged.

If the first cell comes from `syntax arg=other`, omitting
`arg` selects the provider’s `other_b` settings. Supplying
`other` explicitly can select the caller’s settings for the
same name. A range such as `expand Give(dst,apply,..,1)` can
omit the prefix and override a later condition. Check a supplied
suffix together with the default prefix, even if that default
copies an earlier input. A default `syntax prefix={prior}` can
also read a local column set by `static for {prior} in [spare]`.
Passing `{prior}` for a required `syntax prefix` can select that same
provider cell from `static for key in [{prefix}]`. A copied input can
also name the binder. With `syntax prior=spare,syntax prefix=prior` and
`static for prior in [first]`, omitting both selects `first`.

If the caller names that column `left`, a later list
`[{arg},left]` can read `first` in its second row. Apply that
row’s conditions before joining the role name.

The caller can also name the outer column `` `left` ``.
Passing `` {`left`} `` as `arg` in `` [{arg},{`left`}] `` makes
both cells read `first`, including when only row 0 is active.
In `static for (peer,prior) in [other first]`, name `prior`
`` `left` `` and `peer` `blank` to select `first`. Exchanging
those names selects `other`. An ordinal or surrounding loop
preserves the field selected in each active row.

For an optional or required tuple, check every position the
caller can name. Passing `(v,{idx})` as the binder for `(0,1)`
supplies `1` to `{idx}`. In `static for fields in [(first,lane)]`,
passing `(v,key)` for `fields` and `{key}` for `syntax key`
selects `lane` in `fn(key):word` and `fn({key}):word`. Passing
`(key,v)` selects `first`. For `fn({key}_tag):word`, check
`lane_tag` and `first_tag` in the files that supplied each cell.

With `place dst`, `fn({dst}):word` can read the provider’s
`dst` role. Written inside `static for {dst} in [first]`, it
reads `first`. An earlier default `fn({dst}):word` keeps `dst`,
but the default `fn({dst}_tag):word` can read `first_tag`.

A heading default can name another column in the tuple
or an enclosing loop. If `syntax outer` receives
`outer` and `` syntax `inner` `` receives `{outer}`, the default
`fn({inner}):word` reads `first` in `(outer,inner) in [(first,lane)]`.
For example, with `syntax {key}` and `static for key in [lane]`,
the quoted column in `` fn(`key`_Tag):word `` supplies the first
part of `lane_Tag`. Review that whole role in the supplying file.
In `syntax part=prior, syntax intro=fn({part}):word`, the default
binds `prior` before the loop begins. Passing `intro` inside the
loop keeps that binding. Annotations also retain their scope. With
`syntax T=Base` and a later `static for {T} in [Lane]`, the heading
`fn(left:T, right:{T}):word` supplied in the loop uses `Base`
and `Lane` respectively. If that same heading is a syntax default
after `T=Base`, both annotations use `Base`.
A quoted piece can also name a type. With `` syntax `T`=Base ``,
`` fn(src:Price_`T`):word `` selects `Price_Base` inside
`static for T in [Lane]`. Check `Price_Base` in `referencedTypes`.
If callers can supply the piece, review the other matching names too.
In `` Price_`T`_`T` ``, both occurrences select the same piece.

If `` expand Pay(dst,`East`) `` passes a name to `syntax area`, a
helper can use `area::At` as the byte offset and `Fee::{area}_Lane`
as the value to store. Review `East::At` and `Fee::East_Lane` in
the expansion’s `constants`. A pin that omitted either read can
allow that edit. Run `./vive package contract DIR --entry Use`
for the public fragment `Use` and save the selected values.

Within a template or its selection, expansion and input rows, `constants`,
`columnTypes`, `rowTypes`, `referencedTypes` and `referencedFrames` can gain names.
For example, a helper receiving `Price_{key}` can gain
`Price_B.rows` when you add another table with offsets. Removing
the offsets from a pinned `Price_A.rows` still breaks the pin.
Each saved name must keep its entire value in the same row. The ordered
`references` list can add new names if the saved names still occur in the
same order, with the same repetitions. All other fields must match.

For example, [LocalRate](../tests/integration/compatibility/1.0/local_rate.vive)
in package `rates` version `1` adds a base fee to a selected price. A
pin listing only `Fee::Base` in `constants` still passes when the
compiler also reports `Fare_East_East::Price`. If the price rises from
7 to 8, this pin allows the default to rise from 9 to 10. To cover the
price as well, run `./vive package contract DIR --entry LocalRate`,
review the template and [save both prices](../tests/integration/compatibility/1.0/local_rate.json).
Either price change then fails admission with a source or packed provider.

A saved contract can use literal UTF-8 or JSON escapes for the same package and file names. Omitted fields retain inferred behavior. The editor and compiler enforce the same promises. Editing only the contract triggers admission for that package. To review a proposed change that violates the old promise, run `contract` again. This query infers the root’s current properties while enforcing dependency contracts. Actual admitted properties govern ordinary calls and object-only imports.

## What a library publishes

`interface` lists the root package's public modules. Each module maps the
names callers can import to the symbols used in `contracts` and
`optimization`. A re-export retains its defining symbol. An exported
type brings its inherent methods, even if the package publishes the
type under a new name. The `.vpkg` written by `pack` also retains private
definitions needed to link workers and expand templates.

In a procedure's `contracts` row, the sixth field lists pairs of
`[goal, conditions]`. A goal with `null` conditions always applies.
Otherwise every listed application must select its default body for
the goal to apply. Use `contract --entry` to see those applications
under `when` and to pin the public requirements.

A method's `bindings` entry combines the implementations available through
the package. Each receiver's `bounds` uses the public method's type parameters.
For example, `[["order", "T"]]` requires an ordering for `T` even if the
implementation calls that parameter `U`.

```sh
wire=core/tests/integration/packages/wire
archive=$(mktemp -d)
./vive package interface "$wire"
./vive package pack "$wire" -o "$archive/wire.vpkg"
```

Place the archive beside the client directory and change the dependency to `wire = { artifact = "../wire.vpkg" }`. The interface and native objects are trusted compiler outputs. Editable sources and VIR go through admission.

For a shared declaration, `logicalCall.formals` preserves its public
labels and modes even when the implementation renames its slots.
If `select(..)` forwards a local `x` and
the provider changes the required input from `x` to `y`, the next build
resolves the call again against `y`, even if both slots have the same type.
An exclusive-slice function also keeps its public signature in source and
compiled packages. For example, if `quantity` accepts `edit child:mutslice<word>`
and `n:word=7`, a caller can pass a whole child with `quantity(edit child)?`
or select a window with `quantity(edit data[lo..hi])?` from a buffer or
child. A two-child provider can receive
`visit(edit data[a..b], edit data[c..d])?` from the same parent.
A change to a trailing default takes effect on the next build.

A provider can receive existing children directly, for example through
`match try m.measured(edit right, edit left, n)`. If a refusal result
starts in a vacant slot, the package exports only the direct child
worker. A new window or split can refuse before the handler creates
that result.

Each saved source slot carries a `mode` of `place`, `read`, `edit` or `value`.
Core derives the required readonly positions from those slots after
expanding the layout. If a compiled package cannot be decoded, the
diagnostic includes the decoder error. For a damaged ZIP archive the
driver also names the affected file. Replace a truncated download with
a complete copy. Older archives that lack slot modes
need a new build. Use the consumer’s compiler to repack the library at
the path its clients reference, then refresh the client lock and build.

```sh
./vive package pack ./wire -o ./wire.vpkg
./vive package lock ./client
./vive package build ./client --locked
```

If you only have the archive, ask its publisher for a build with your
compiler. An archive can omit worker bodies, so it cannot replace the
library sources in the pack command.

An [archive](../Vive/Compiler/Package/Image.lean) carries its dependencies' declarations and native workers,
including a worker first called by a later client. For example, two
libraries can import the same type alias. An application can use the
alias and call a method provided by either library, even if neither
library calls it internally. Packing both libraries shares identical
declarations and selected bodies from their common dependencies.
To link an application, the [builder](../tools/packages/images.py)
sends Core the reachable workers and record layouts in dependency order.
It skips repeated identical layouts and sends differing copies of a
source header to Core for comparison.

When the compiler [merges imports](../Vive/Compiler/Package/Imports.lean),
archives and source modules must agree on
[shared declarations](../Vive/Compiler/Package/Union.lean) and where
they were defined. For example, an older archive
may define `Deque` in `owned_deque.vive`, while the installed library
defines it in `deque_storage.vive`. Optional summaries supplied for the same
worker must also agree. Native workers with the same symbol must match in
target and object bytes. When the dependency graph stays the same, editing
a source file keeps the comparisons between unchanged archives. Replacing
an archive repeats the comparisons for it and subsequent suppliers.

If a new compiler infers a fact the old archive lacks, the build can
report `conflicting effects`. A `duplicate visible declaration` names
the two packages that disagree. A label such as
`owner@1/lib.vive::Index` points to the original member even if an
import renamed it. A `conflicting prebuilt workers` error identifies
the two archives and their shared native symbol. For a checked procedure
it also names the original file and member. Repack the affected
archives with the same target, sources and SDK as the consumer. Update any
explicit revision pins and refresh `vive.lock` with `vive package lock`.
Refreshing the lock alone leaves the archived definitions unchanged.

A generic body in an archive can contain comparisons simplified when
the provider was checked. For `sizeof<T>()`, `alignof<T>()` and the
stride of a view of `T`, the answers depend on the eventual type
argument. If you compiled such a provider before draft 463, rebuild
it from source and repack it. Changing only the consuming compiler
cannot undo a comparison folded in the archive.

The interface omits optional slot fields when they have no value.
If you read it directly, use a lookup with a default, such as
`slot.get("loanFrom")` in Python. The same applies to `secondView`,
`byteSource`, `derivedForget`, `placeHome`, `binding` and `brand`.
A borrowed slot still carries its origins. `contract` and `signature`
show the logical interface.

An archived worker’s `capabilities` object is empty when no channel,
publication or transaction grant is present on any boundary. Otherwise
it contains all three grant sets (`entry`, `yes` and `no`).
The [worker codec proof](../../proofs/lean/ViveProofs/Packages/Codec/Worker.lean)
covers both representations.

A source region's `nativeLeaf.region` object has `address` and `extent`
strings. The extent is a field name, `"1"` for a single object, or `"-"`
for an intrinsic. The codec writes a two-string array `[address, extent]`
only for an internal field loan whose words also name an intrinsic.
The [`region_source` proof](../../proofs/lean/ViveProofs/Packages/Codec/Procedure.lean)
shows that every source field pair uses the object form.

| Archive content | What it allows |
| --- | --- |
| Mandatory contracts | Admit calls with the declared types, generic bounds, methods, grants, effects, occupancy on each exit and returned-loan origins. The public view hides private targets while the archive retains their linking symbols. |
| Required checked definitions | [Instantiate generics](../../surface/tests/inference/package-numeric-schemes/README.md), initialize types that grant `derive zero` and evaluate computed tables. A table keeps the checked bodies of its transitive callees, including separately compiled helpers. For Reference execution or import into a caller, select a concrete body by name, such as `--body wire_read` or `--body packet.valid`. Repeat the option for its callees, or use `--body '*'` for all available bodies. |
| Target-specific objects | Link an opaque worker for the matching target configuration. Its native call retains the write-back, status and cleanup protocol. |
| Optional summaries | Reuse facts about memory and effect-free exits. `--no-summaries` omits these facts. With no applicable summary the caller keeps its own checks. |

A concrete worker can forward a read-only scalar to a private generic
helper. The archive records the permission checked at the concrete type,
so an [object-only caller](../../surface/tests/inference/private-numeric-generics/README.md#change-a-caller-in-a-package)
can forward the same argument even with `--no-summaries`.

For example, suppose `pub proc hold(ctx:word,other:word)` forwards both
inputs through private helpers. A read can require checking a generic
call even in an unreachable block. If checking `other` would expose a
writable loan on a read-only owner, the archive can still grant a read
of `ctx` when its helpers pass the check. See the
[package example](../tests/integration/packages/import_contracts.py).
Declare `read ctx:word` to make loss of this permission an error in the
defining package. Use `--body hold` to let an importer check the wrapper
and its private generic helpers.

If `pack` cannot include an explicitly named body, it fails without
replacing the archive. Use `./vive package signature ROOT` to list
public names. A dependency archive must already include any body you
want to republish.

A host entry can use a summary to skip a call that would do nothing.
For example, a disposer might return immediately when its handle is zero.
The [compiler](../Vive/Core/Optimize/EarlySuccess.lean) looks for an entry
comparison of word inputs or literals with a direct success exit. Only
assignments to scratch words may precede it. A status-only entry checks
the host arguments first. On that exit it can return without changing
the thread’s cancellation state. If the worker has work to do, the entry
still protects the call through publication. Debug entries execute the
worker on both paths.
The [path proof](../../proofs/lean/ViveProofs/Optimization/EarlySuccess.lean)
checks the shape of the worker path that a summary describes.

A split summary lets the caller use two disjoint byte windows returned
on success, including when it lends a subwindow as the input. The
[check](../Vive/Core/Optimize/LoanSplit.lean) inspects both the splitting
procedure and the helper that issues the two views. A shared origin
or a foreign signature alone cannot establish separation. The
[return proof](../Vive/Core/Optimize/LoanSplitProof.lean) covers the
Reference calls and their writebacks. When linking an opaque object,
the compiler trusts the summary published with its worker.

To report which inputs a procedure may read or write, the compiler
starts at the places it observes and follows their possible sources
back to the inputs. A call with many inputs and outputs shares one
list of possible sources. The compiler records effects on success,
on refusal and during the call, including paths that never return.
The [wide-call study](../../benchmarks/studies/core/compiler_exports/README.md#wide-calls)
measures what it costs to publish these summaries.

For example, a callee can establish that an index it returns has four bytes available in a particular view. The caller can reuse that bound for a four-byte read and a one-byte read on the same exit. Replacing the index or descriptor invalidates the fact, and a join keeps the width both paths establish. A window argument needs its own preflight before the callee runs. The [returned-index fixture](../tests/integration/packages/returned_indices.py) checks these rules for source edits and object-only dependencies.

If an opaque worker’s contract rules out ordinary refusal, the caller can skip testing for that outcome even with `--no-summaries`. An invalid window still takes the refusal path before the call. A fault in the worker still takes the cleanup path and preserves writes already made. The [package tests](../tests/integration/packages/native_ownership.py) exercise both cases alongside a successful call.

## What the compiler reuses

Within a fixed set of declarations, the compiler can [look up a record
once](../Vive/Core/Requirements/Structural.lean) when several procedures
need the same permission to discard or dispose of it. Native planning
uses the same mechanism for immediate type dependencies. The index is
local to that set of declarations. It stores a result only when needed,
and generic type applications use the ordinary query.

To build the same sources with several native toolchains, use one manifest
path, Vive installation and cache for `package emit` or `vive.stage`.
Each client can have its own output directory. If one client is already
generating C, another that needs the same project waits and reopens the
cache. Clients with current inputs can read concurrently. By default, each pair of
manifest and compiler paths has its own database and writer lock. A
long build in one checkout does not delay a commit in another or keep
that checkout's write-ahead log open.

On first use, the driver caches worker source names and public `codes`
tables from each package's checked declarations. Repeated C generation
can read these records without loading every procedure signature.
Replacing a package's checked declarations invalidates its records.

To share work across checkouts, use the same compiler installation and cache.
Stage the base once. Choose `--seed-from` for a checkout that will serve as
a baseline and `--reuse-from` for a temporary experiment.

```sh
./vive package emit base -o generated/base
./vive package emit branch -o generated/branch --seed-from base
./vive package emit experiment -o generated/trial --reuse-from branch
```

Both options can read a committed snapshot. If the previous source files
retain their saved stamps and the loader used direct package-relative sources
with sibling imports, the driver can compare both copies byte for byte
at their relative paths, including nested directories. If a symlink
redirects a source file or directory, the driver checks its new origin
and provider grants even when the file stamp is unchanged.
Dependencies must still match. Other moves and debug builds read the
package again and compare resolved inputs. A missing cache allows a cold build.

Use `./vive package build branch --seed-from base` to build directly,
or `./vive package build experiment --reuse-from base` for a disposable
build. Both publish the requested native outputs. Compatible objects and
linked products can be reused when the compiler, target, flags and
resolved inputs match. Workers with provider headers
recompile against the new include directory. Their headers can differ
even if all Vive sources match.

`--seed-from` initializes an empty destination with a full copy of the
database and then saves the new work there. A populated destination keeps
its own history. `--reuse-from` discards its cache updates, so the trial
alone cannot supply a baseline for a later checkout. Neither option
writes to the other checkout's cache. See the [wheel commands](../../python/README.md#generate-c-for-an-existing-build).

An optimized worker reading a literal table from a separate source
object can index the provider's read-only array directly. The provider
owns the data and keeps its ordinary callable entry. Editing values
rebuilds the provider, while changing the length or element type also
updates readers that use its bounds or layout. When the optimizer knows
the index at a call site, it replaces the read with the selected value
or follows the refusal edge. It tracks the provider's body in the
reader's recipe, so editing a value can also rebuild that reader.
Packed readers call the provider. A later link can change a word table’s
length and stored cell width while keeping its checked signature. In
`[exports]`, use the name of the `pub table` or its public reexport to
select that provider. A declaration-only dependency also uses the
callable interface. See the [replacement example](../tests/integration/packages/native_objects.py).

For successive checkouts, `--cache-key worker` selects a writable
store by package name, version and key within the compiler's cache.
Matching [release wheel installations](../../python/README.md#generate-c-for-an-existing-build)
share a compiler identity. Development and custom compilers use the
executable path and its file stamp. Concurrent builders share the same writer and publication locks.
Each build reads its own checkout. Renames, unavailable sources and
changed inputs follow normal admission. Native provider headers and
debug locations stay tied to the current source tree. Separate keys
keep independent histories. Combine the key with `--seed-from base`
to initialize it once from an ordinary checkout, then use the key
alone for subsequent builds. `--reuse-from` selects a read-only
checkout snapshot and cannot be combined with a writable key.

A build or emit that keeps its work reports `cache_entry`, the subdirectory of
`$XDG_CACHE_HOME/vive/packages` (default `~/.cache/vive/packages`) or
`--cache DIR` for that manifest or named store and compiler. Once all builders and readers
have stopped, remove that subdirectory to free one obsolete copy. Other
checkouts keep their own copies, and staged files remain usable.

Repeat a build with the same cache and inspect its JSON report. For a no-op
build the driver can validate the output with a file stat and report `cache_hit`.
For GNU-style options such as `--cflag=@compile.rsp` and `--ldflag=-Wl,@link.rsp`,
the driver tracks the response files, including nested `@file` arguments.
When you pass `-include` or `-imacros`, it asks the C preprocessor which
headers those options read. Editing those headers recompiles the objects.
Host-specific flags such as `-mtune=native` also apply inside a response file.
Changing a linker response file, `LIBRARY_PATH` or `LD_RUN_PATH` relinks an
executable or shared library and reuses its objects.
Changing `CPATH` or `C_INCLUDE_PATH` recompiles the workers because the same
include can select a different header. If the compiler or linker reports
a relative file path, each build checks it against the current working
directory.

Pass `--provider-object FILE` to link a specific object or archive. When
linking an executable or shared library with custom linker options on Linux
or macOS, the driver also records the files selected by the linker. For
example, if `--ldflag=-lfoo` selects `libfoo.a`, replacing that archive
relinks the product and reuses the Vive objects. Use an explicit path if a
new library could appear earlier in an unchanged search path.

If the compiler builds a C source during the link, Vive also tracks that
source and its headers. Some compilers report only the last source when
several are linked together. An incomplete report or a linker option such
as `--verbose` that mixes diagnostics into the trace prevents reuse. Vive
still writes the product and relinks on subsequent builds. For incremental
links with several C sources, compile them separately and pass each object
with `--provider-object`.

Each build reads a SQLite snapshot. If another builder commits first, Vive
checks the revisions it consumed before committing its own edits. A changed
revision forces a retry even if the plan used only that revision number.
Builders whose inputs are unchanged can commit their edits independently.

| Report fields | What caused work |
| --- | --- |
| `seed_status` and `seed_seconds` | With either option, `copied` means the target started from a snapshot, `read` means the trial opened a snapshot, `local` means the target used its own cache, and `missing` means no committed seed was available. The time covers opening the cache and any copy and is included in `check_seconds`. |
| `checked` and `reused` | [Admission](../Vive/Compiler/Package/Admission.lean) compares the resolved procedure, nominal origins and callee frame facts with the [saved inputs](../Vive/Compiler/Package/Memo.lean). New declarations or changed lookups can affect callers. Unaffected occupancy and unwind results survive an edit. [Scoped import tests](../tests/integration/packages/scoped_imports.py) |
| `planned` and `imported_bodies` | Planning groups workers into native units. A private helper can share an object with its callers when they all belong to that object. In host-only builds, a sole C caller can own the worker and its private helpers in one object. Shared state handles, saved banks and archive references retain separate workers. Header-inline exports keep their own placement rules. A caller in another object or an additional export can require a separate symbol. The planner records the decisions described below. |
| `optimized` and `objects` | The former lists recipes rendered to C. The latter lists generated units compiled to objects. A changed recipe can render identical C and reuse its object. |
| `linked` | Object, provider or link inputs changed. Compiler identity, target, flags and runtime inputs also participate in cache selection. |

The driver starts the `seconds` and `check_seconds` timers just before it resolves the manifest. To include Python startup and imports in a comparison, time the whole command. Queries such as `check`, `interface` and `run --entry` skip loading the native build planner. They load the archive reader for `.vpkg` inputs and create a thread pool only when independent packages need to be checked. Both setup costs fall inside the timers.

Release builds can import a loop helper when it and its hot callees
fit within the caller's original instruction count. Local word
copies, folded constants, byte argument lengths, returns and loan
cleanup cost zero. At entry, seeding a vacant scalar result from an
unchanged input also costs zero. Choosing a result in a branch or
publishing a computed value still counts toward the budget.

A straight-line worker may just move whole values or forward one scalar
through copies, wraps or projections. Such transfers cost zero. Outside
a loop, an insertion that consumes just the item and returns every input
on refusal is also free. When the combined frame passes checking, the
insertion replaces the call and takes its two original exits. The planner
considers [small scalar helpers](#compile-a-host-export-with-its-callees)
after the budgeted choices. An edit that moves an input copy across
a branch can change a whole group's placement, even if the body stays
the same size. [Native edit tests](../tests/integration/packages/plan_calls.py)

Both calls in `invoke parallel next(n, a) | next(7, b)?` stay named
workers even if the next instruction compares `a` with `b`. The same
package can inline an [ordinary call](../tests/integration/packages/plan_calls.py)
to `next` elsewhere in the procedure.

In a speed build, Vive can inline a one-call adapter that prepares local
slots and passes an aggregate or slot storage. It searches from the entry
and its direct callees, stopping at an inner loop with multiple calls.
It can follow an adapter's single-use callees up to a loop, recursion or
dispatch to shared workers. The C compiler can then construct a result in
place and discard writes to a dead scalar copy on refusal. [Edits to the
caller's own places](../tests/integration/source_forms/logical_calls/arguments.py)
remain observable.

In a library, a worker can also return a reference to a record, variant or
array in indexed storage. A speed build can inline the lookup and a chain of
one-call workers that forward or project the reference. Once the chain
produces a value, only callers with no fresh outputs can extend it. For
example, [map membership](../../surface/tests/stdlib/hashmap/table.vive)
uses the lookup to update a caller's count.

For a library export that calls a private producer once and reads fields
of its fresh result, both speed and size builds can inline the [producer
and its caller](../../surface/tests/records/modules/alpha.vive). This lets
the C compiler omit unused fields even in deeply nested records.

An export can forward a scalar input and pass a literal by value in the
same call. In the [genesis writer](../../benchmarks/cases/ports/defradb/source/genesis_block/lww.vive),
the caller supplies the priority and the export fixes the entry count.
A speed build can inline a single-use, loop-free callee here. This leaves
existing inline decisions and specialization of nested calls intact.

For an unchanged package graph, the driver can reuse admission without
loading each declaration and its imported contracts. It compares the ordered
package inputs, current source files and aliases, and each package's saved
revision. If another checkout replaced a dependency in the shared cache,
Vive checks that dependency before using it again. For a reborrowed worker,
it remembers which procedures the entire graph calls. An
[edit that adds a caller](../tests/integration/packages/plan_storage.py)
can restore the worker's ordinary entry.

A caller may infer a type argument from an imported worker's result or
a field of an imported value. For example, with `type Tag<I> = word`,
changing a result from `Tag<u8>` to `Tag<u16>` can change what a caller
gets from `sizeof<I>()`. A [warm package check](../tests/integration/packages/import_types.py)
uses the revised declaration even though both types occupy one word.

An [input check](../tests/integration/packages/import_contracts.py) can
depend on a private implementation selected at an unreachable call. If
the implementation or binding changes, Vive can recheck the caller even
when its source and the imported declaration are unchanged.

An imported fragment can call a private function with an omitted
argument. If the function’s default changes, Vive rechecks the caller
against the new default in the defining file. A same-named function in
another file keeps its own defaults.

When a fragment stores a worker in a private interface, changing the
method's input width can change arithmetic inside the worker. The
[package cache](../tests/integration/packages/import_methods.py)
rechecks the consumer that binds the worker to this method.

An edit can take time even when every procedure appears under `reused`.
The [source loader](../Vive/Compiler/Package/Sources.lean) reads the changed
package and resolves its [imported calls and templates](../Vive/Compiler/Package/Scope.lean).
The [checker](../Vive/Compiler/Package/Load.lean) compares the new inputs with the saved ones.
An editor keeps the [typed result](../Vive/Compiler/Package/Product.lean)
and compares the normalized inputs in memory. The
[build cache](../Vive/Compiler/Package/MemoFile.lean) stores the same inputs
as text. Both keep one copy of the procedure after slot
placement and loan cleanup. When a body needs checking, Vive derives the
names visible inside it from that declaration. This also covers value inputs
and staged results. If an edit leaves the input encoding unchanged, the
driver keeps the existing copy in the database. Procedures collect the
named types they use in a stable traversal order, including type arguments
and nested fields. Moving a record declaration leaves a procedure's
admission intact. Changing only the source line of a record field
preserves the native plan while debug builds and reports use the new
location. An unchanged build skips admission.

When requests overlap, the package driver runs separate compiler processes.
Sequential requests reuse the most recently idle process so the next phase
can reuse its memory. The processes exit when the build ends.

With `import tree (TreeKey as Key, tree_lookup as lookup)`, the
client uses the chosen type and procedure. Adding `OtherKey` leaves
both selections unchanged.

An explicit `methods tree.step` selects the declaration for
`counter.step()?`. Without a selection, an inherent method belongs
to the module that declares the nominal type. An alias retains that
identity. Adding another interface to a dependency cannot switch
the client's receiver call.
[Example and edit test](../tests/integration/packages/import_methods.py)

The disk cache stores each procedure's checked frame and inputs together.
A rebuild reads the frames in declaration order and writes only changed rows.
On both a first build and an edit, Vive expands the current declarations
and looks up calls from computed tables. The [loader](../../proofs/lean/ViveProofs/Packages/Loader/Product.lean)
supplies the package identity and the current files that define templates.
Private handler lookup uses these inputs even when a saved frame is reused.
Before checking the package,
it requests any missing helper bodies, including those of imported
tables. An unrelated call still depends on its provider’s interface.
If a callee cannot be resolved from these declarations, the driver
can retry with more dependencies.
The [source reader](../../proofs/lean/ViveProofs/Surface/Files.lean)
can translate groups of files concurrently and collects them in declaration
order. It reports the same first error as a sequential reader. The
[package loader proof](../../proofs/lean/ViveProofs/Packages/Loader/Checked.lean)
traces each admitted module to the path and text that reader translated.
Without a pinned contract, admission preserves the prepared sources exactly.
With a pin, `Loader.Reviewed` identifies the JSON read from the contract path
and the successful dispatch review. Admission prepends the resulting read
keys to `uses`. The rest of the prepared sources stays unchanged.
Large frames can also be checked in parallel.

In the saved inputs, a source line with no attributes needs only its words.
A slot with no other attributes needs only its name, type and live bit.
The [key reader](../../proofs/lean/ViveProofs/Packages/Codec/Recovery/Key.lean)
recovers the same normalized procedure, including any call details or loan
origins. This encoding stays inside the cache.

The cache stores each referenced record declaration once per package.
Each saved frame lists the names it depends on. During an edit, Vive
compares each declaration with its saved definition once. A missing or
changed definition [prevents reuse](../../proofs/lean/ViveProofs/Packages/Codec/Recovery/Saved.lean)
of every frame that depends on it.

During native planning, units share the immediate dependencies of
each record used without type arguments. For a concrete application
such as `Pair<u32>`, the planner computes dependencies with those
arguments. In both cases each unit keeps the declaration order of its
required records.

When checking a package resolves generic calls, the compiler uses the
same concrete call graph to publish worker permissions and effects.
An original procedure keeps its SSA graph if dispatch preserves the
target and frame of every call in its body.
[Worker selection](../Vive/Compiler/Package/Specialization.lean) checks
the authorized origins and assigns link names.
[Relabeling](../Vive/Compiler/Package/Workers.lean) changes the call targets
in the checked code and preserves every allocated operand, value and block parameter.
Refreshing an interface from an archive can reconstruct this graph from
the checked declarations. [The selection proof](../../proofs/lean/ViveProofs/Packages/Selection.lean)
shows that both routes select the same procedures.

Each checked procedure supplies one [saved frame](../Vive/Compiler/Package/Unit.lean)
to both its archived body and the editor memo. It records cleanup actions,
occupied slots at each instruction and implicit discards. The
[publication proof](../Vive/Compiler/Package/Admission.lean) shows that
sharing these facts gives the same two outputs as capturing them separately.

The checker builds each group of 64 occupancy bits once and skips empty groups in a
wide frame. Later changes update just the relevant group. The
[occupancy proof](../Vive/Core/Check/Flow/Presence.lean)
relates both operations to the state of each slot. When
a mask needs more than 64 bits, the [image writer](../Vive/Compiler/Package/Image.lean)
encodes the changes in one pass over the mask array. An empty row
reuses the previous mask. [The decoder restores every mask](../Vive/Compiler/Package/MaskDeltas.lean).
Existing archives with full masks remain readable. To share a checked body with an older
compiler that cannot read `xor64`, pack it with that compiler. Native
objects, headers and the calling convention are unaffected.

For a replan, the driver streams the selected checked bodies from the
cache. Derived equality, ordering and hashing workers have names based
on their operation and concrete type. Editing a map user can therefore
reuse its key workers without loading unrelated exports to recover
their names. A host that needs no shared disposer or saved stack can
keep a single-callee body even when an edit adds work after the call.
The staging report counts the workers visited across plans
in `plan_workers`. The [link planner](../Vive/Compiler/Package/Link.lean)
uses the same configuration to [place workers](../Vive/Compiler/Package/Placement.lean)
and build an ordered list of [native recipes](../Vive/Compiler/Package/Recipes.lean).
The [link plan](../Vive/Compiler/Package/Plan.lean) records the inputs to each
object. The [plan writer](../Vive/Compiler/Package/PlanFile.lean) sends the recipes
and a shared table of record and worker definitions to the driver. Two workers with the
same symbol can have different bodies. They share a table entry only if
their encodings agree. The [index proof](../../proofs/lean/ViveProofs/Packages/Codec/Text/Intern.lean)
covers lookup and order. The [publication proof](../../proofs/lean/ViveProofs/Packages/Codec/Text/Plan.lean)
covers both output files. The driver saves each recipe with indices into
the link target’s shared table. A saved index keeps its definition until
the last recipe using it is replaced or removed. When an edit moves a
definition within a recipe, its name identifies a candidate in the previous
recipe. The driver compares the complete encodings before reusing a live
slot. It expands only recipes requested for rendering or inspection.

The compiler keeps the recipes from a full or incremental plan until
the next operation. If that operation renders the same plan, it can use
the recipes in memory. A `together` group can use them when every member
comes from the same plan. A new process, a group that needs an older
member and hosts sharing a disposer read their saved recipes from disk.

The [rendering proof](../../proofs/lean/ViveProofs/Packages/Codec/Text/Rendering.lean)
relates an individual recipe in memory to the one read from disk for any
link policy. The driver supplies the same table owners, frame layouts
and inlining choices in either case.

A rendered object
records which revisions of those recipes it used. Two targets can share
a render when the saved revisions are still available and the ordered
recipes match. If a revision has changed, the driver renders again.
It recompiles only if the generated C changes.
The [staging report](../../python/README.md#stage-sources-for-a-c-or-c-build)
separates checking, planning and rendering from native compilation.

For `edit rows[i]`, the compiler names the adapter after the handler
and the storage type. Private handlers include their module name.
Adding another indexed edit earlier in the package keeps existing
adapters and their callers eligible for reuse.

Run `./vive package loops PROJECT --entry MODULE.MEMBER` to inspect one export.
`package loops` plans the library with the same exports, profile and worker
placement as a native build. It needs no C compiler. Omit `--entry` to see
all units or name an export to follow its calls after placement. In the JSON,
each unit lists its generated C `file`, locally imported bodies (`imports`),
external worker symbols (`calls`) and loop `profiles` for speed and size.
The `sources` table maps worker symbols to declaration names and locations.
Prebuilt objects list their archive and calls without loop profiles.
For calls that cross an explicit `native.separate` boundary, a unit’s
`separateCalls` maps the linked symbol to its selector. A source file
selector applies across files. A `file#worker` selector also applies to
callers in that file. The import budget applies independently.
An imported body is available for inlining. The final machine code also
depends on the C compiler and target flags.

Builds, C exports and loop reports start from the host entries and follow
references in their code and headers. Entries sharing a disposer stay in
one object. When all callers import a worker, its standalone object can
be left out. An installed object can still require that worker through an
external call. Packing an archive keeps every planned worker for future links.

The [loop planner](../Vive/Compiler/Package/LoopBodies.lean) looks for
shared helpers called on each iteration. Its budget counts instructions
in the unit’s own non-cold procedures, including helpers without loops.
It charges for the extra work a new body brings in. Importing it gives
the C compiler more opportunities to optimize the loop. Editing that
helper can then rebuild the caller’s object too.

For example, borrowing a field at a fixed offset from an unchanged input
reference adds no work to the estimate. A computed index still counts.
The estimate treats assigning a literal error code to a fresh scalar
and dropping that scalar as bookkeeping when it is returned only on refusal.
For a straight-line worker that returns a product of literals and cannot
refuse, count one store per scalar literal. Subtract the cost of the
call and its first result store. If the stores cost more, the extra
work counts against the caller's import budget.
A scalar wrapper that forwards one input to a primitive ambient operation
can also share its caller's unit. An explicit `native.separate` boundary
still applies to the wrapper and to its callee.

Sometimes a wrapper repeatedly calls one helper, such as the key
calculation in a comparison. If the wrapper takes and returns words
and the helper always returns one word without side effects, the planner
can share one definition across those uses. The extra call frames in
the original loop must pay for the helper. Editing the helper can
change this decision even when the signature stays the same.

A wrapper imported into the loop can pass a constant to a larger worker.
The planner groups call sites that supply the same constants. Each
smaller specialized body counts once against the remaining budget.
For a forward scalar body, the planner counts the integer operations
and tests that survive specialization, including both reachable arms
of a branch. It also charges for repeated copies across callers.
If the worker calls helpers in a loop, calls may survive specialization
when each remaining helper costs at most one instruction. The plan
tracks those costs so editing a helper can change the import decision.
The helpers also count against the budget and keep their explicit
separation boundaries. A varying selector can prevent specialization.

Two calls with the same fixed argument can share one scalar helper.
For example, a caller can sign-extend two coordinates at the same
width. The planner can import the helper when each fixed argument
tuple belongs to one caller and the ordinary helper cost fits the
remaining budget. The C compiler can then fold the width in both calls.

A fixed scalar query with one call site may be the only dependency of
an original worker. The planner considers this query after the repeated
calls, using the ordinary cost of the helper and its dependencies. One
final group may complete the unit’s remaining callees. If a query calls
a helper inside a loop, the traversal planner prices the loop.

A call can also supply a constant length. For example, two
wrappers might pass different fixed slices to one public reduction.
If that reduction has no callees and uses the input length as the
upper bound of an unsigned loop, each wrapper can import its
checked body. This gives the C compiler the trip count. The planner
considers these imports after the ordinary choices. All calls to
the helper in the unit must supply a known length for the same
input. The charge is the greater of the regular cost and the
largest length minus the original instruction count. This
estimate allows for expansion of the loop. A long reduction can
therefore stay in a separate object.

Use `--emit-dir DIR` with `build` to inspect generated C, the symbol index and byte-access remarks in `bounds.json`. `--profile dev` skips body imports and expensive Core passes and selects Clang `-O0`. Release uses `-O3`. `--thinlto` lets Clang optimize across object boundaries. The [package planning code](../tools/packages/planning.py) tracks dependency changes, and the [compiler export study](../../benchmarks/studies/core/compiler_exports/README.md#independent-packages) describes the measured tradeoffs.

Within one caller, the [body planner](../Vive/Core/Optimize/ImportBody.lean)
[classifies each callee](../Vive/Core/Optimize/ImportBody/Callees.lean) once.
It projects the callee's indexed accesses onto the arguments at each call
site. Each site must justify its own body import. Core rechecks the
composed frame before using it.

Several units may import the same helper. The planner folds calls and
checks the helper once when those units can see the same definitions.
Units in a separately compiled file can see its own helpers, so the
planner applies that file’s policy. It keeps the packed body and the
dependencies each unit must watch. The temporary SSA graph is released.
Sharing lasts for one link and leaves each unit’s recipe unchanged.

On a later release edit, the driver can plan one concrete worker and
replace its complete copies in units that open local definitions. This
requires the same layout, call dependencies, imports and boundary facts.
A budgeted choice, a table initializer, or a call that could use a
prepared frame keeps ordinary planning. The changed units still render
normally. `planned` lists the refreshed units, while `plan_workers` counts
workers visited in the planner requests. Debug builds and reports that
include source locations always plan from the current sites. The
[recipe proof](../../proofs/lean/ViveProofs/Packages/Receipts/Copies.lean)
states which observations must agree for replacement to reproduce the
fresh worker and its read receipt.

For a driver or manifest change run `./dev check packages` from the repository root. The [integration fixtures](../tests/integration/packages) exercise source and archive consumers, public promises, native calls and rebuilds. The [dated compiler study](../../benchmarks/results/2026-11-14-linear-compiler/README.md#packages-and-rebuilds) records timing and memory for its specific workloads.

For the object-placement algorithm, loop import budget and a worked returned-index example at revision `6110b25923`, see the [package design at that revision](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/design/packages.md).
