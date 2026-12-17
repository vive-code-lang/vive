# Build and export Surface programs

Use `./vive build` to turn a call with known inputs into a standalone executable. To supply arguments at runtime, build a package or export a callable function. The examples below follow [the same sum function](spec/examples/sum.vive) through all three representations, from Surface source to checked Core to native code.

The examples use files from the repository. Run `./dev build` and follow the [Surface quick start](README.md#start-here), or install the [Python wheel](../python/README.md) and use `vive` in place of `./vive`. Native builds need a C compiler and linker. Run `vive build-lib --help`, `vive core-api --help` or `vive emit-core-exports --help` for their options. External Lake queries require a checkout. [Update draft programs by hand](../docs/migration.md) before building them. See the [CPU target matrix](../docs/spec/CPU.md#supported-targets) for deployment.

Use the generated owner when a host method
[takes](../core/design/packages.md#transfer-a-mobile-value-to-a-host-method)
or [returns](../core/design/packages.md#return-an-owner-from-a-host-method) a resource.
The C++ adapter requires C++20 and `VIVE_CPP_SPANS` before the package header.

A [region adapter](../core/design/packages.md#keep-one-value-at-a-stable-address)
that initializes or edits native storage needs a `region:` grant in
`vive.toml` for its declaring module. Run `./vive check DIRECTORY`
to check its worker and the package grants together.

For a package with many C entry points, [group explicit exports](../core/design/packages.md#declare-dependencies-and-exports)
under `[[exports]]` to specify the symbol prefix and placement once.

## Choose the entry point

After `./dev build`, start with `./vive check` on a file or project. The installed compiler uses `vive` in place of `./vive`.

| What you want to check | Command | Result |
| --- | --- | --- |
| Surface or Core source | `./vive check FILE` | Core checks the linked procedures and their exits. |
| A Surface module and its imports | `./vive surface check FILE` | JSON gives the source profile and `core_admission`. |
| A client with an explicit Core provider | `./vive check FILE --core-library LIB` | The Surface driver checks the bindings and reports `core_admission`. |
| A package, manifest or archive | `./vive check PROJECT` | The package driver checks the project and its dependencies. |

For a selectable procedure, declare `import proc adjust` in the client.
Pass `--core-library FILE` to select a file that publishes `adjust`.
The client must see just one public implementation of that name.
If the import conflicts with a local procedure, value type or selection,
rename it or remove `import proc adjust` to use the existing declaration.
Callable exports and generated callers import that provider and the original
client. Keep both files available at the emitted relative paths.
[Provider and relocation example](tests/component/test_named_exports.py)

Use `./vive run FILE --entry NAME --inputs VALUE...` to call a checked entry.
Choose a public name from the `functions` array of `./vive api FILE`. If the file declares
`pub import "steps.vive" (next as advance)`, use `--entry advance` for
`run`, `build` or `emit-core-export`. In a library bundle use
`--entries advance`. Each call reaches `next` in its defining file.
The typed `run` command accepts a [package](#call-a-package-function-by-its-declared-types)
or an archive. Arguments follow the declaration order. For an
out-of-range integer, the diagnostic gives the bounds and the type name
available to the caller. Check `status` even when
the command exits 0.

| Status | Meaning |
| --- | --- |
| `ok` | `result` is one returned value, an array of several values, or `[]` for none. |
| `err` | The procedure refused. `result` is null. An `error` field carries any refusal payload. |
| `trap` | A worker fault unwound the call. The command exits 1. |

Named inline edits appear in `edits` on either return. `mutableBytes` shows
the final contents of editable byte buffers in argument order, even after a
fault. A tool failure such as reaching the Reference step limit has no
returned frame.

For the [Core host ABI](../core/spec/SPEC.md#reference-execution-options),
use `./vive run FILE NAME VALUE...`. That positional form and `opt probe`
print scalar results and edits as numbers, including 0 or 1 for Booleans
and unsigned words for floating bits. The positional form accepts one JSON
value per aggregate input. Records, arrays and variants use the same
typed JSON on both calls, including their nested fields. A JSON string
can use literal UTF-8 text or Unicode escapes. For example, `"🙂"`
and `"\ud83d\ude42"` pass the same text.

```sh
./vive run surface/spec/examples/observations.vive echo '{"tag":"Miss","payload":[]}'
```

For a closed service, use `./vive run FILE --observe` to
see physical rows and protocol receipts.

## Pass inputs to an entry

Pass integers in decimal and Booleans as `true` or `false`. Use `hex:`
followed by byte pairs for a byte view and `span:` followed by comma-separated
decimal words for a word span. Alternatively, pass the whole argument list
as one JSON array. Inside JSON, quote integers whose magnitude exceeds
2⁵³ − 1. In the result, such integers are decimal strings.

For `f32` or `f64`, pass a decimal or `bits:WORD`. In a JSON array,
quote negative zero and bit patterns. Floating results and edits use
`"bits:WORD"` so another call can recover signed zero and every NaN
payload. The [example](spec/examples/observations.vive) keeps the bits of
`x` when `active` is false.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry reset --inputs '["-0.0",false]'
```

```json
{"status":"ok","result":false,"edits":{"x":"bits:9223372036854775808"}}
```

This call writes the first byte, then refuses the read at index 9.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry replace --inputs hex:0123 9
```

```json
{"status":"err","result":null,"error":11,"mutableBytes":[[42,35]]}
```

If parsing fails, `S_INPUT` identifies the argument or its field. A count
error lists the expected labels in order. Each aggregate counts as one input.

## Read a record or tagged result

Use an object with the declared field names for a record. A variant takes
a case name in `tag` and an array of ordered fields in `payload`. Fixed
arrays take one element per position. These rules also apply to nested
fields. To supply one array argument, wrap it in the argument list, as in
`--inputs '[[1,2,3]]'`.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry echo \
  --inputs '{"tag":"Hit","payload":[{"count":"18446744073709551615","temp":"bits:0","flags":[true,false]}]}'
```

```json
{"status":"ok","result":{"tag":"Hit","payload":[{"count":"18446744073709551615","temp":"bits:0","flags":[true,false]}]}}
```

A reference `&T` takes the same JSON as a value of `T`. A slice `T[]`
takes an array of those values, including an empty array. For `bytes[]`,
each item is a `hex:` string. The call borrows a snapshot. Here `pick`
uses the first packet's count as an index into the slice.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry pick \
  --inputs '[{"count":0,"temp":"bits:0","flags":[false,true]},[]]'
```

```json
{"status":"ok","result":{"tag":"Miss","payload":[]}}
```

For `view<T>` and `mutview<T>`, supply `hex:` bytes in the native layout
of whole elements. Field validation happens when the worker reads an
element. A write can initialize an invalid field and preserves padding.
Here `Cell` has a Boolean byte, one padding byte and a 16-bit score.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry initialize --inputs hex:ffcc3344 0
```

```json
{"status":"ok","result":258,"mutableBytes":[[1,204,2,1]]}
```

When an entry returns a loan, Reference copies the selected value or
interval into the report. A reference returns the value, a slice returns
an array and a byte or typed window returns a `hex:` string. The same
rule applies to a refusal payload. A typed window includes its padding.
The report carries no pointer or permission to edit the original.

A returned `take` appears in the declared payload order even when it
keeps its input slot. For example, `-> src, tail:mutbytes@src ! src`
returns two snapshots on success. On refusal, `error` holds the final
bytes of `src`. On both exits `mutableBytes` includes the edited input.

Here [`packet`](spec/examples/observations.vive) reads a two-byte big-endian
size and advances `pos` after checking the extent. Increase the size
to four and the call refuses with `pos` still zero.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry packet --inputs hex:0003616263 0
```

```json
{"status":"ok","result":"hex:616263","edits":{"pos":5}}
```

A read-only host record takes an object with its declared fields. Use JSON
strings for `str` and arrays for slices of text or host records. Reference
reads one snapshot throughout the call. It does not run host callbacks.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/observations.vive --entry mark \
  --inputs '[{"labels":["ok"]},"hex:ff","ok"]'
```

```json
{"status":"ok","result":true,"mutableBytes":[[1]]}
```

By-value JSON inputs and results need copy and forget permission at every
level. Inputs also need public constructors. A result can include a
`pub sealed variant` whose cases callers may match. For owners and opaque
layouts, write a Vive caller that handles the value and returns an observable
result.

## Call a package function by its declared types

Use `vive signature PROJECT` to find the public name and argument order. This [package procedure](../core/tests/integration/packages/mixed/client.vive) accepts a buffer and a byte offset.

<!-- vive:run -->
```sh
./vive run core/tests/integration/packages/mixed --entry packet.accept --inputs hex:01000000 0
```

```json
{"status":"ok","result":true}
```

Both success and refusal exit 0. Read `status` and inspect any returned byte edits. An invalid input fails before the call. To run a packed copy, [include the checked bodies](../core/design/packages.md#what-a-library-publishes) for the entry and its callees.

## Build a fixed-input executable

`run` executes a checked call in Core Reference without creating temporary files. `build` generates C for that call. The host compiler (`CC`, default `cc`) compiles the entry and its observation runtime together. The driver links the system math library for operations such as square root. Both `--opt 2` (the default) and `--opt s` discard unused sections when linking. Use the [size examples](tests/build/size/README.md) to compare outputs and file sizes.

The inputs become part of the program. Its generated `main` keeps the entry’s protocol grants and `!{spawn}` bound. A file that publishes a service with `pub import "port.vive" (close as finish)` can bind inputs for `finish` without repeating the service’s protocol imports. Set the output path with `-o` or `--output`. Its parent directory must exist. The compiler stages the build there and replaces the destination only on success. Calling the binary again repeats the same calculation. File imports keep their original targets even if the project directory contains spaces.

<!-- vive:run -->
```sh
out=$(mktemp -d)
./vive build surface/spec/examples/sum.vive --entry sum_to --inputs 20 -o "$out/sum" >/dev/null
"$out/sum"
```

```json
{"status":"ok","rows":[{"bank":0,"next":0,"word":210,"receipts":[],"saved":[]}]}
```

The binary prints Core's observation. Its first row holds the result word, 210. The typed `run` command observes the declared result directly. Use `emit-core` with the same `--entry` and `--inputs` to inspect the program before native compilation. For a command-line application with runtime arguments, use the [package driver](../core/design/packages.md#build-and-run-an-application). The [key-value server](../examples/durable-kv/README.md) includes a manifest, client and shutdown instructions.

Add `--debug` to step through the original files and imported calls. It
selects `-O0`. Use `--debug-info` to keep the selected `--opt` level
and include source locations. The compiler may fold an entire call
with constant inputs. See [native debugging](../core/design/debugging.md#step-through-an-imported-call).

## Build a service with no inputs

An executable `main` starts with vacant slots. It can return several
words, release all its owners and return nothing, or report protocol
receipts. Check it with `./vive check-exe FILE` and use `./vive run FILE`
for the Reference observation. Build it with `./vive build FILE -o PROGRAM`.
A file containing `pub import "worker.vive" (deliver as main)` launches
`deliver` with the same grants and rows as the original service.
The build reports profile `frame`. A generated caller uses one raw word
row per scalar result or edit, in formal order. Each exit publishes
its own live places. Vacant rows report `null`. Integers use their
64-bit word representation, Booleans use 0 or 1, and floats preserve
their unsigned IEEE bits. For example, an `i16` result of −2 appears
as 18446744073709551614.

The [channel and transaction example](../core/examples/service.vive)
commits once even when the acknowledgement is lost.

<!-- vive:run -->
```sh
out=$(mktemp -d)
./vive build core/examples/service.vive -o "$out/service" >/dev/null
"$out/service" --lost-ack | python3 -c 'import json, sys
r = json.load(sys.stdin)
print(r["status"], r["channel"]["received"], r["transaction"]["applied"])'
```

```text
ok [713] 1
```

If a file must keep a [private sibling grant](SYNTAX.md#share-private-operations-with-a-sibling)
and you want to bind inputs, name the procedure something other than
`main` and select it with `--entry`. A typed module can also export its
own qualified `main`.

## Build a callable Linux library

`build-lib` compiles a public function with arguments supplied by its caller. This Linux example builds a library and links a C client against its generated header. The client calls the same function with two different inputs.

```sh
out=$(mktemp -d)
./vive build-lib surface/spec/examples/sum.vive --entry sum_to \
  --export-name vive_sum_to --output "$out/lib"
cat > "$out/client.c" <<'C'
#include <inttypes.h>
#include <stdio.h>
#include "vive_sum_to.h"

int main(void) {
    for (uint64_t n = 10; n <= 20; n += 10) {
        struct vive_sum_to_result result = vive_sum_to(n);
        if (!result.ok) return 1;
        printf("%" PRIu64 "\n", result.out_v0);
    }
    return 0;
}
C
cc -std=c11 -I"$out/lib" "$out/client.c" -L"$out/lib" -lvive \
  -Wl,-rpath,"$out/lib" -o "$out/client"
"$out/client"
```

The client prints `55` and `210` on separate lines. Read success fields when `ok` is true. A successful `Result` can carry the tagged `Err` alternative.

An entry with refusal results also has a `refused` flag. For example, [`split`](../core/tests/integration/source_forms/frame_places.vive) sets `ok` and returns `out_low = 2` and `out_high = 1` for input 18. For input 0 it sets `refused` and returns `out_low = 7`. If no flag is set, there is no payload to read. Build with `--entry split` and use the [C caller](tests/build/library-group/split.c) to exercise both exits. See the [Core struct rules](../core/spec/SPEC.md#returning-a-c-struct) for field names and shared slots.

A framed entry can call procedures in other files. For example, building [`compute`](../core/tests/integration/tooling/entry.vive) follows two imports to [`increment`](../core/tests/integration/tooling/arithmetic.vive). Keep the imported files in place until the build finishes.

The output directory must be new, with an existing parent. It contains `libvive.so`, the C header, `api.json` and license notices. Wait for `manifest.json` before reading the bundle. The builder publishes it last, after rechecking the source and any provider. A single entry defaults to the C symbol `vive_entry`. With `--export-name`, use an ASCII C identifier beginning with `vive_`.

The C compiler sees the selected entries and any required frame runtime in
one translation unit. Under speed optimization, Vive requests inlining for
a private worker at the end of a single-use call chain that returns a fresh
record, variant or array. It can also specialize [calls with fixed and
dynamic scalar inputs, aggregate adapters and indexed lookups](../core/design/packages.md#what-the-compiler-reuses).
This lets the C compiler construct results in place and read fields
directly from borrowed storage. If an export reads fields from its sole
private callee's fresh result, a size build can inline both workers too.
Only the public entry points are visible outside `libvive.so`. The [saved-word example](../core/tests/integration/linked_calls/banks.vive) restores a word saved by a nested call. Its [C caller](tests/build/library-group/saved.c) links against the bundle alone.

On Linux, the linker retains the system math library (`libm`) when a generated operation needs it. The [floating-point caller](tests/build/library-group/math.c) combines [fused multiply-add and square root](../core/tests/integration/typed_lanes/maps.vive) through `libvive.so`.

The `--entry` option takes the public Vive name. For a quoted name such
as `` `next-value` ``, use `--entry next-value` with `build-lib` or
`emit-core-exports`. A single native export defaults to `vive_entry`.
For a native group, give it a C-compatible alias in the source, such as
``pub import "client.vive" (`next-value` as next_value)``, and select
`--entries next_value`.

To publish several entries, pass distinct public names to `--entries`. The bundle adds an umbrella `vive.h`, per-entry headers and APIs, and the ordered symbol mapping in its manifest. Core checks the complete source graph, including unused declarations, before it renders any selected entry. The builder compiles the selected entries together in one C translation unit. Each entry has a private prefix for its workers and internal types. The builder waits for the host C compiler and linker to finish the whole selection. It then checks the source files and import targets against the captured graph before publishing the manifest.

A local `repr C` record has the same C name with `--entry` and `--entries`.
For example, build [packets.vive](../core/tests/integration/objects/packets.vive)
with `--entries make sample`. The [C caller](tests/build/library-group/packet.c)
takes a `vv_obj_Packet` from `vive_make` and passes its address to `vive_sample`.

Entries that borrow the same host record use a single public C type.
Build [hosts.vive](../core/tests/integration/checked_optimizer/hosts.vive)
with `--entries guarded dynamic`. The [C caller](tests/build/library-group/host.c)
passes one `struct vv_host_Point` to both functions. The entry headers
declare the record. The bundle supplies shared runtime types in
`vive-abi.h`, so the C client needs only the bundle
directory on its include path. For the optional C++20 span adapters, define
`VIVE_CPP_SPANS` and add the matching `core/runtime` directory to the
include path. If an export would hide a runtime header such as
`vive_spans.h`, the bundle includes its own copy as `vive-spans.h`.

Two libraries that import `std.result` can exchange a `Result<word,word>`
snapshot even if their projects or Vive installations are in different
directories. In the [result example](tests/build/library-group/result.vive),
select `--entry create --export-name vive_create` in one project and
`--entry read --export-name vive_read` in the other. The [C caller](tests/build/library-group/result.c)
passes the first result’s `out0` by address to the second library.

```sh
out=$(mktemp -d)
./vive build-lib surface/tests/build/library-group/plain.vive \
  --entries increase flip choose at -o "$out/lib"
```

[Standard modules](../core/std/modules.md) import the declarations they use.
Pass `--core-library FILE` for each procedure provider.
See the [provider and client example](tests/build/library-provider/README.md).

For `build-lib`, the running Surface compiler checks and reloads
providers by default. To use a separate declaration reader, pass
`--core-query interpreted` or `--core-query compiled`. Setting
`--lake PATH` or `LAKE` also selects a separate reader and defaults to
interpreted mode. These options also apply to `core-api`, `context` and
`edit`. Direct source commands such as `check`, `run` and
`emit-core-export` admit the client and provider together. Pass only
`--core-library FILE` to select their provider.

The compiler checks the client and provider together and generates all
selected C entries from the same captured files. A provider or a relative
import can be a symlink. The builder rechecks the files and their targets
before publishing the manifest. If it reports `S_STALE`, run the build
again after the edits finish.

A client can import both `std.search` from the installation and
`"std/search.vive" as local` from beside the client. Set `VIVE_LIBRARY_ROOT`
to the directory containing `core/std` to choose a different trusted
installation.

Use `--opt s` for size optimization and `--link-layout compact` for the compact ELF layout. See the [single-entry](tests/build/library/README.md), [group](tests/build/library-group/README.md) and [compact-layout](tests/build/compact-layout/README.md) examples for independent C callers and the profiles they exercise.

## Export runtime inputs

Use `emit-core-export` to inspect or compile a procedure with runtime inputs. Its `--map` file records the exported name in `core_entry` and the originating Surface locations in `mappings`. Use `core_entry` when passing generated files to Core tools.

If the generated module imports the defining file, keep that file and
its dependencies available. A [column read](tests/component/test_named_exports.py)
such as `Rate::fee[i]` keeps this import if the column comes from
another file or `Rate.fee` already names a different worker.

A signature that uses a local type, alias or named frame also keeps its
defining file. For example, given `type Key<I> = word`, an exported
`make():Key<u8>` and `width<T>(x:Key<T>):word` still share the same
`Key`. Calling `width(make()?)?` infers `T = u8` even though the stored
value is a word. [Executable examples](tests/component/test_named_exports.py)

Keep the defining file for callable exports and launchers if it declares
local types and a dependency imports that file or supplies a public method
or policy. A private helper can use a local type to select an override.

For a linked entry the source map points to the declaration in the
defining file. To inspect instruction locations in a closed program,
use `emit-core --inputs` with the same arguments as `run`.

With the request API, an explicit `source` buffer can produce a
single-entry snapshot with its own local types. To share types, save
the issuer and request it by path. If a link needs the defining module,
give the source a `.vive` path. Save the text or pass it at that path
in `files` on replay.
Supply the actual destination as `outputDir` to relocate imports. The CLI
gets this directory from `-o`.

For `pub fn pass<K:key>(x:word):word => x`, use `--entry pass --export-name keep`.
The declaration still has `<K:key>`. Select it with `--entry keep` in the generated file.

```sh
out=$(mktemp -d)
./vive emit-core-export surface/spec/examples/sum.vive --entry sum_to \
  --output "$out/sum.vive" --map "$out/sum.map.json"
./vive check "$out/sum.vive"
entry=$(python3 -c 'import json, sys; print(json.load(sys.stdin)["core_entry"])' < "$out/sum.map.json")
./vive export "$out/sum.vive" "$entry" vive_sum_to > "$out/sum.c"
```

The emitted procedure keeps its name, `sum_to`. For names that need backticks, the generated header adds them and `core_entry` keeps the plain name. Roles and group roots named `` `true` ``, `` `false` `` or `` `else` `` keep their backticks in the Core body. Bare `else` introduces a refusal target. The caller selects `vive_sum_to` as the C symbol. Here `nativeC export` emits `bool vive_sum_to(uint64_t x0, uint64_t *result)`. On success it writes the result and returns true. A trap returns false and leaves the output untouched. A successful Boolean false writes zero and returns true. The [direct export contract](CORE_INTERFACE.md#direct-runtime-scalar-export) covers structured results, and the [native manual](../core/tools/native.md) covers C and Rust bindings.

See [named callable composition](tests/named-exports/README.md) for an example with two modules. A caller importing the generated file sees the same published type names, field access, constructor defaults and `derive zero` initializers. To rename the entry, pass `--export-name` with a fresh [Core name](spec/SPEC.md#s-export-001). A linked product uses `pub import` to keep the defining file's scope. When copying the module, Vive renames the declaration and its calls. For standalone `emit-core` or `build`, choose a concrete scalar procedure. To bind a generic procedure, call it from a concrete wrapper. The generated entry is `main`. When copying a local `main`, the compiler renames it and its calls.

A copied `frame State x:Cell<Tone>` uses type names from the generated
file’s imports. With `import hue (Shade as Tone, Cell)`, the field
still holds a `Cell` of the imported `Shade` type.

With `import hue (Item as T)`, a copied `get<T>():hue.Item` that
returns `..0` uses the initializer for `hue.Item`. If `Item` is an
alias that hides the product granting `derive zero` or one of its
type arguments, the generated unit imports the original procedure. Keep that
procedure’s file available when building the unit.

For a local `type Item<X> = Box<Kid,X>`, a `make<Kid>():Item<Kid>`
that returns `..0` keeps the record `Kid` in the first position and
uses the caller’s parameter in the second. In a physical body, write
`call ..0<Item<Kid>> result ?` to use the same initializer.

Supply values for the live word slots in order. The single vacant word can appear anywhere and can get its type from an exit. For `in left:word r right:word ok left r:word right err left right`, `--inputs 3 15` sets `left` to 3 and `right` to 15. [Example](tests/component/test_named_exports.py)

The generated `main` carries the worker's protocol grants and preserves its result on each exit. For a [channel service](../core/tests/integration/linked_calls/service.vive), run `./vive run FILE` on the emitted file without an entry argument. Core supplies the initial grants and reports the channel activity and result rows. A callable host entry cannot supply these grants.

Some frames need their defining file. For example, [`slice_match.vive`](../core/std/slice_match.vive) can call a private helper in a sibling file. Its export imports the original file, so keep that file and its dependencies in place. An export containing just an import has no new instructions to map. Select the original procedure by name with Core's `run` or `export` command.

To inspect a private helper, use `./vive signature FILE --entry NAME` in its defining file. For a package, use `./vive signature PROJECT --entry 'file.vive#name'` with the path of the implementation relative to the package root. See [how a helper consumes a permit and retains its view](tests/operations/retire/README.md).

For several public procedures, use `emit-core-exports` with a repeated `--entry` and a fresh `--output-dir`. Add `--bundle` to generate one importing Core module. The manifest lists the Core entry names and map files. See [grouped exports](tests/export-groups/README.md) for an example.

A bundled value module selects its Core providers automatically.
For `emit-core-exports` and `build-lib`, pass `--core-library FILE` for each
additional provider. For example, `--core-library first.vive --core-library second.vive`
selects [two providers](tests/component/test_provider_export_groups.py)
for every entry. Use a dotted standard name such as `std.utf8` for the
installed provider or `./std/utf8.vive` for a local file.

The emitted Core refers to its dependencies by standard name or by a
path relative to the output directory. Keep those files available when
compiling the exports. The group’s manifest records a joint
`provider_revision` separately from the client’s source revision.

This example exports both bounds of a sorted search. The second entry returns the index after the last 3.

<!-- vive:run -->
```sh
d=$(mktemp -d)
./vive emit-core-exports std.search --entry lower_bound --entry upper_bound --bundle \
  --output-dir "$d/search" > /dev/null
./vive run "$d/search/exports.vive" bundle_entry_1 span:1,3,3,6 3
```

```json
{"status":"ok","result":3}
```

## Inspect a call

With the [installed compiler](../python/README.md#look-up-a-call), run
`vive signature FILE --entry NAME` to see the inputs, outcomes and
call forms. Use `./vive signature` in a checkout.

Use `api` for a module's public contract. Use `signature` in the caller's
file to include private helpers and imports. It reads headers before
lowering the body, so it works while you are writing the caller.
Keep the backticks in a call form. For example, `` item = `Value`(amount)? ``
calls the inspected procedure even when the type of `item` has a `Value` case.
For case construction, the hole editor suggests `.Value(amount)`.
The destination identifies the variant even if its type was inferred
from a result in another module.
Likewise, `` `sizeof`<u16>()? `` selects a procedure. The unquoted
`sizeof<u16>()` queries the type's size.
[Executable call forms](tests/component/test_package_signatures.py) ·
[File query example](README.md#find-how-to-call-a-procedure)

In the frame profile, `parse` and `api` both print the resolved
physical access modes and vacancy markers. For example, a bare `dst`
in a raw `in` clause appears as `dst?:vacant`.
[Physical frames and fingerprints](spec/SPEC.md#physical-frame-procedures)

A whole-module `api` includes the public symbols and values in `codes`,
ordered interface methods in `protocols` and table dimensions. In the
[status facade](../core/tests/integration/compatibility/1.0/status_api.vive),
`tables.text.length` counts packed bytes. `tables.text.offsets.length`
counts the row boundaries, including the end of the final row.
For a numeric column such as `Price::count[i]`, look up
`tables["Price::count"]` to get its storage type and length.
If [a reexported method and a table share the name `lookup`](../core/tests/integration/source_forms/logical_calls/members.py),
find the method in `functions` and the indexed reader in `tables.lookup`.
If `pub type Price = word` shares its name with `pub codes Price = Fee=17`,
find the type in `aliases.Price` and the value of `Price::Fee` in
`codes.Price.members`. Editing `Fee` changes the module fingerprint.

Look in `templates` for a public family, fragment or signature.
For example, `templates["..Row"]` describes the inputs spliced by
`..Row`. A whole signature uses the same key prefix.
In [rates](../core/tests/integration/compatibility/1.0/rates.vive),
`templates["..Receipt"].header` is `fn`. The
[buyer](../core/tests/integration/compatibility/1.0/invoice.vive)
imports it as `Sale` and writes `fn buy:Sale => count`.
Run `./vive signature core/tests/integration/compatibility/1.0/invoice.vive --entry Sale`
to see the suggested header and both results.

If you re-export a fragment’s parameter type as `Size`, both queries show `Size`.
A private alias applies to `signature` inside your file.
[Aliased fragment example](tests/component/test_modules.py)

For a declaration family whose generated inputs omit their types, check
`roles.default` and `roles.named` on the family’s API entry. These
types and the `arithmetic` mode come from the family’s defining file.
In a family with parameter `Lane=Other`, `places x:Lane` gives `x`
the supplied type. In ``pub fn Use(x, y:`Lane`):word => word(x +% 1)``,
`y` uses the literal type `Lane`. If `Lane` and `Other` are aliases,
the [API reply](tests/component/test_modules.py) lists both under `aliases`.
Check `constants` for code values used in parameter defaults, input
types and generated catalogs. If a column reads a caller-selected
member of a private catalog, look here for the available values.
The same applies to an assignment such as `out = Rates::{key}.cost`.
For `Rates::{field}[i]`, check `columnTypes`. An entry such as
`"Rates::cost": "word"` gives the type of the indexed value.
For bytes or floating-point values selected by member, look for
an entry such as `"Names::First.label": "bytes"`.
For a flat table, `"Price_A": "word"` covers indexing. For iteration,
look for `"Price_A.rows": "word"` in `rowTypes`.
An indexed default such as `amount:word=Rates::fee[0]` records the
column type even when its name is fixed.
If `syntax cell=Rates::fee` supplies `cell[i]`, check `columnTypes`
where the index occurs, including in a helper’s expansion row.
Look there too if a syntax default supplies the index. For instance,
`syntax field=cost[0]` makes `Rates::{field}` an indexed read.
If both maps contain `T.rows`, check the flat table under
`columnTypes` and the offset row under `rowTypes`.
For example, `ViewHeapSort` in `std.view_sort` defaults to
`HeapTies::KeepEqual`, whose value is 0.
If a `static codes` declaration uses a loop or fragment, check
`patterns` for the declaration and `selections` for the rows of
a named collection. Under `expansions`, a contributing fragment
shows its member rows and any explicit code selections. A shorthand
member uses the family’s column, so look for that value on the family.
Check the order of declarations in that family. An earlier catalog
can supply a loop’s rows. A cell read before that declaration can
come from the defining file. An array size can use the later catalog.
A `u8<Prices>` column reads `Fee` as `Prices::Fee` at that point.
If the caller supplies `c`, `lookup`, `by` or `columns`, check where
the schema starts. For example, `c columns` and `columns extra`
give the same positional cell different columns. The report covers
both layouts when the row fits both. For `fee{tag}: Paid{tag}`,
check the members that the column’s catalog supplies for those rows.
If the caller can select either `feeA` or `feeB`, the report includes
both columns’ possible members and defaults.

Suppose an instance defines `Pick1` and `Pick2` in a counted loop.
For `u8[Pick{index}::Size]`, check those declarations in `selections`.
If the defining file also supplies `Pick3`, check `Pick3::Size` in `constants`.
For `static for key n in Tint_{shade}`, open `collections` in the
selection to see each collection’s rows. For `Tint_{shade}::Color` or
`Tint_{shade}::*.len`, look up the concrete names in `constants`.
Check the same lengths if a suffix such as `.{property}` can select
`len` in an array dimension.
When a fragment receives a literal `shade` or uses its own fixed
default, inspect the matching catalog in that expansion.
A key such as `book=Tint_B::Color` identifies a catalog selected
through the caller’s `book` argument.
For `static for key in items` with `items=Keys` or `items=[Red]`,
`rows` shows the default. A caller can still replace it with `[Blue]`.
In `using f:Pick<{key}> := fn`, the caller’s `[Blue]` uses the
caller’s type `Blue`. A default list `[Red]` written in the fragment
uses its module’s type `Red`.
Check `signatures` for all matches of a splice such as `..Hue_{key}`.
If a bare family input shares a catalog’s name, check whether the selector
quotes its root. A quoted root selects the literal catalog.
In a generated worker’s array size, `` Keys::Start.`mask` ``
selects a declared column. `Keys::Start.mask` selects the member’s bit.
For `..Tint_{shade}:u8` in a record, resource or variant case,
check `fieldGroups` for the labels each available collection supplies.
For `(Book::Start.text ..Suffix.text)`, check `byteSplices` on the
family or the fragment that contributes the row. It shows the selected
bytes, including a whole column in row order for `..Suffix.text`.
A public fragment with syntax or static inputs can contribute rows
to a caller’s catalog. Check the fragment’s own `patterns` for member
names and its `expansions` for rows from nested helpers.
A family or fragment can use a private signature in a generated
header or closure. Look under `signatures` for those inputs, defaults
and exits. This includes a signature passed by name to a nested helper.
A signature supplied by a caller has no fixed shape here. If the
caller selects part of a name such as `..Hue_{shade}`, look for
`name` on each matching signature. Even with `shade=R`, a caller
that supplies `B` can use the inputs and defaults of `Hue_B`.
A loop over `[B]` fixes that choice.
For a stored closure such as `using f:Read_{tag} := fn`, check
`methods`. A fixed suffix `A` selects `Read_A`. The quoted literal
`` `B` `` selects `Read_B` and its input and result types. If callers can
override `tag=A`, the report also includes the other matching interfaces.
With `syntax copy=tag` and a fixed `tag=A`, a loop `static for tag in [B]`
selects `Read_B` at `f:Read_{copy}`. An annotation supplied earlier as
`syntax method=:Read_{copy}` still selects `Read_A`. A byte write through
`src.Lane_{copy}` in that row selects `Lane_B`. Check it in `aliases`.
With `static for {tag} in rows` and a public `rows` input, the caller
can select `Lane_B` through `src.Lane_{tag}` even with `tag=A`.
The same holds if `static for tag in rows` is nested inside
`static for tag in [A]`.
[Closure examples](tests/component/test_context_formats.py)
In `static for Args in [Blue]`, a worker using `..Args` gets the
inputs of `Blue`. A private signature called `Args` contributes
only if the worker uses it. In a fragment with `` syntax `Args`=Blue ``,
`` ..`Args` `` selects the supplied signature and `..Args` stays lexical.
[Signature selection examples](tests/component/test_modules.py)
For a declaration family, `headers` shows worker headings and named
signatures the reader can resolve before instantiation. A heading such as
`pub fn {name}(x:word=3):word` shows the placeholder `name` and the
default for `x`. Query the instantiated worker to see its concrete name.
For `signature Args(x:word=3)`, look for `..Args` even if the family
declares no worker. The caller can splice the group into its own worker.
For `frame Counter n:word x:word`, compare `frames.Counter.names`
as well as `slots`. Swapping two word slots changes which value a
positional call receives first.
`data` lists the family’s readable type and code declarations in order,
with the same placeholders. For example, `CompactFloatCodec` shows the
fields of the `Decoder` and `Encoder` records it generates.
For its readers, open `selections`. The loop over the three formats
shows one heading named `{Read}_{name}`. Substituting `decode_compact`
and `bf16` gives `decode_compact_bf16`.
For a `namespace scale` selection, a heading named `read` gives
`scale_read`. Its input types reflect the block's `places`. A heading
with a different policy from the family shows its own `arithmetic`.
The same view shows the typed inputs and exits of a generated
`asm fn` or a worker with an `= core` body.
For conditional assembly, open the worker’s `selections`. If a branch
calls a guarded `asm fragment`, its `expansions` show the argument
and condition that decide which instructions the branch can emit.
An instruction operand such as `v18.{lanes}{cell}` adds no byte layout.
Check static range bounds as well. An empty range emits nothing.
The report gives each grouped field its type, so `x y:word`
appears as `x:word y:word`.
When a syntax input builds a keyword such as `pub` or `fn`, look
for the written heading in `patterns`. For `f{tail} name(..Inputs)` with
`tail=n`, the `signatures` list also describes `Inputs`. For `f bind worker arrow n` with
`syntax worker=fn:Read`, supplying `:=` and `=>` makes `f` a local
function. Look for `Read` in `signatures` even across a helper call.
For `using f:Reader := fn => n`, check the template’s `methods`
for the inputs and exits that `Reader` supplies.
For a worker declared as `fn name:Sig`, compare the worker in
`headers` with `Sig` in `signatures`. If `Sig<T>` uses
`firm.Item` and you import `Item as T`, both show `firm.Item`
for the imported type and `T` for the parameter.
If `fn name<T>(..Row)` splices a group with a field of that
imported type, look up `firm.Item` in the inventory.
Check `patterns` for the exact spelling of a generated input or field.
For example, `{tag}_size:word` becomes `row_size:word` when the caller
passes `row`. Literal `tag_size:word` keeps its name. In
`family Build name T` with `static for {T} in [u32]`, the input
`` n:`T` `` keeps the declared type `T`, `n:T` uses the caller’s
type and `n:{T}` uses the column. Check `patterns` for the
quotes or braces that identify the type. This also works for
indented record fields. If the family gives `T` a private default
such as `Outer`, the `n:T` field brings `Outer` into the review.
A change to a private type can change the fingerprint. For
`n:Size_{tag}` with an overridable `tag=Red`, a caller can also use
`Size_Blue`. If a loop or a helper fixes `tag` to `Red`, only
`Size_Red` contributes. The same rule applies to a default like
`syntax size=Box<Size_{tag}>` used as `n:{size}`. These types stay
private. If the fragment declares `syntax lib=Ink, n:lib.Item`,
look for `lib.Item` in its parameters. Its default selects `Item`
through `Ink`. With the same parameter, `` n:`lib`.Item `` selects
the import named `lib`. For `Box<lib.Item>`, the
report can name the defining `Box` and show the argument as
`{lib}.Item`. If you import `Item as T` and the fragment has
a `syntax T` input, read `` `T` `` as the imported type and
`T` as the caller’s operand. With `static Lane`,
`` v:`Lane`[Lane] `` uses the definition’s type for the element
and the caller’s count for the length. A single `v:Lane` reads the
declared type even if a helper fixes `static Lane=2`. The type
still appears in the inventory.
If a helper declares `syntax T, n:word=sizeof<T>()` and the caller
supplies `Lane` for `T`, look for the caller’s `Lane` in the inventory.
An explicit `n` skips that default for this call. The same rule
applies to numeric properties such as `Lane.bit_width`.
If a live record input `Lane` has a field named `max`, `Lane.max` reads
the field. `sizeof<Lane>()` reads the type in the defining file.
Given `type Alias<X> = X`, `Alias<Lane>.max` uses that same type.
In `static if Lane.bit_width == 8`, `Lane` also names the type.
Inside `` static for `Lane` in [Other] ``, `{Lane}.bit_width`
still reads the file’s type in that condition.
For `static if Alias<Lane>.bit_width < 12`, check that the printed
condition keeps the first `<` next to `Alias`. The second `<`
compares the width with 12. Both `Alias` and `Lane` are reached.
If a fragment takes `` syntax `T`=Left `` and loops with
`` static for {`T`} in Names ``, `` Alias<`T`> `` uses the input
and `` Alias<{`T`}> `` uses the column. With `Names=[Right]`,
look for both `Left` and `Right` in the inventory.
With `static Byte=3`, write `` `Byte`.max `` to select the file’s type.
Look for `Lane`, `Alias` and `Byte` in the inventory.
For `place T, syntax Names=[Small]`, a default `sizeof<T>()`
still reads the file’s `T`. Inside `static for {T} in Names`,
`Bits{T}.bit_width` can select `BitsWide` when the caller passes
`[Wide]`. Look for both `BitsSmall` and `BitsWide`.
With `syntax op=ops.sizeof`, a caller can still pass `sizeof`
for `op<Lane>()?`. Look for `Lane` in the inventory. A helper
receiving `ops.{name}` calls a function in `ops`. The module
prefix excludes the intrinsic. Check the type argument in the
inventory even for a qualified call. A function selected by
`ops.{name}` can use that type’s size or require a specific
width. With `Lane.bit_{part}`, the caller can supply `width`
directly or in a row collection.
Check `references` on the template or expansion for the declared
types behind these queries. Swapping the imports for `L` and `R` in
`sizeof<L>() + 3*sizeof<R>()` changes their order.
A fragment that takes a protected input `` `T` `` can bind two
columns in `` static for (T,`T`) in [(Left,Right)] ``. If a static
binding adds `` T.bit_width + `T`.bit_width ``, look for both
`Left` and `Right` in the inventory.
If the fragment takes `syntax T=First`, check both aliases even
for `T.bit_width` alone. A caller’s own protected column can make
the argument select `Right`. The [imported examples](tests/component/test_modules.py)
also show a repeated slot and a hole inside a longer type name.
Look for both the literal and the selected type if you pass a bare
name into a helper that uses it in a hole. For `expand put(dst,Key)`
with a caller-selected `put`, check `Key` in `aliases`. The caller
can ask for its size. With `expand put(dst,(Key(1)))`, changing
`Key` from `u8` to `u32` can invalidate a caller that requires `u8`.
The same review covers `Key.from_bits(1)` and an explicit type
argument such as `get<Key>(1)?`. For `expand put(..)`, check
`forwarded` for the roles available to the caller’s helper. With
`syntax ty=Key`, a helper can require `ty` and read `Key`. Look
for `Key` under `aliases` even though the operands show only `(..)`.
If you pass `(dst,..)` as `syntax tail` to a helper that calls
`expand put tail`, inspect the nested `expansions` entry. Its
`forwarded` list uses the bindings visible where you wrote `..`.
With `syntax tail=(dst,..), syntax args=tail`, the range can request
inputs declared before `tail`.
The same scope applies to `syntax gap=..` in `expand put(dst,gap)`.
A preceding `Key:word=23` can also supply `syntax ty=Key`. When
the helper asks for `sizeof<{ty}>()`, check the type `Key` in
`aliases`. For `syntax ty=Box<Box<Key>>` or an explicit argument
`Box<Box<Key>>`, check both `Box` and `Key`. For
`Key[Key::Line.cells]`, also check `Key::Line.cells` in `constants`.
Look on the declaring template for a syntax default and on the
caller expansion for an explicit argument.
If `syntax repr=Local` supplies the type in `x:repr := 1.0`,
`{repr}.fraction_bits` or `{repr}.from_bits(raw)?`, inspect
`Local` in `aliases`. Check the same alias for
`syntax op=Local.from_bits` used as `op(raw)?` or offered to a
caller. An unrelated field label or private calculation stays private.
Use the same spelling for the input and the annotation. For example,
`` syntax `repr`=Local `` supplies the type in `` x:`repr` := 1.0 ``.
With `syntax K=Key`, a loop over `[K]` that reads `v.bit_width`
for column `v` selects the alias in the file that supplied `K`.
A default such as `syntax batch=[K]` reads `K` at its declaration.
Even if a helper binds a column named `Key` before iterating
`batch`, the API still reports the original alias.
Inside `static for {K} in [selected]`, pass `[K]` to give the helper
your input. Pass `[{K}]` to give it the selected column.
For `syntax stem=A, syntax rows=[{stem}_{Side}]`, a later
`static for {Side} in [left]` fills the open part of the name.
Forwarding `rows` there gives the helper `[A_left]`.
If you leave the first part open in `{Slot}_left` or `[{Slot}_left]`,
the nearest `{Slot}` column at the read or forwarding call supplies
that part. Its file determines which type the helper reads.
For a forwarded list, `expand pick(dst,{t}.from_bits,{p}::Item.cells)`
can read a type and a catalog from different files. Look for the type
in `aliases` and the catalog cell in `constants`. A name such as
`` `batch.0.1` `` refers to row 0, column 1 of the supplied `batch`.
An unknown `put` can receive two lists in `expand put(tail,(dst,..))`
and pass either one to another helper. Check `source` for their order.
When a helper passes `{key}{(1+2)}` to `put` and `key` comes from
a `static` input, look in the file that captured the evaluated name.
For `nameof(Keys,1)` selecting `Book`, that file supplies `Book3`.
If another helper receives the name as `tag` and sets `cells=[tag]`,
a loop over those cells still reads `{cell}_Cost` from the capturing file.
The helper can have its own `syntax key=High`. In
`word({cell}_Cost::Value) + word({key}_Cost::Value)`, the second
selector reads `High_Cost` in the helper’s file. Both values affect approval.
With `cells=[tag,key]`, the selector `{cell}_Cost::Value` reads both
catalogs, even if the capturing file also calls its input `key`.
In `constants`, a key such as `{key.1}_Cost=Low_Cost::Value` identifies
another supplier of `key`. The number is part of the approval key.
If the helper loops over `cells=[(1,tag),(2,key)]` as `(i,cell)`
and reads the selector only under `static if i == 1`, this call
selects the first supplier.
If the guarded call is `expand Read(dst,nameof({cell}_Cost,1))`,
look in the nested input’s `constants` for the label numbered 1
in that same supplier’s catalog.
If the provider passes `Lane{(n+2)}` to `put`, inspect the matching
type, byte layout or catalog in the entry's contract. A fixed `n=1`
selects `Lane3`. An open input can select other decimal suffixes.
For `Book{side}{(i+2)}` over `[(X,1),(Y,2)]`, check for `BookX3`
and `BookY4`. A private `BookY3` is outside this selection.
If a helper supplies the quoted literal `` `i` `` for `member` in
`Index::{member}`, review `Index::i` even when a bare `i` column
selects a different name.
`operandLists` shows the roles and reads that came from `tail`.
If a helper receives two names spelled `Cell`, their `roles` can
give different types to a worker input. When `argument` is the
same for both, check `source` for the name before substitution.
If the call unpacks `tail`, check the helper’s input for `tail` too.
If the helper reads `{book}::{item}`, either input can keep its
lexical name while the other selects a column. Check `constants`
for those prices too.
A caller’s protected column can supply a label even inside another
row. If a helper receives the label as `key`, check `constants`
for `Fees::{key}` and `Toll_{key}::Rate`. For `sizeof<Bytes_{key}>()`,
look for the matching types in the inventory.
For `sizeof<{key}>()`, inspect the type
where the name came from, even after another helper rebinds the input.
For a private column `T` with value `Right`, forwarding
`` `T` `` to `syntax {key}` can supply `T` in `{key}::Price`
and `Right` in `Bytes_{key}`. Inspect both entries.
For an array input such as `word[Book::{label}]`, check `constants`
for the size supplied by each known row or syntax default.
When the caller supplies `label`, the report includes the other
labels available in that catalog. The same sizes appear when the
worker inherits the array type from `places` or a signature.
An argument can also supply the beginning of a catalog name.
Check the [package report](../core/design/packages.md#compare-standard-library-releases)
for the widths a column can select by matching the argument or
the complete name.
If a caller supplies the default in `x:word=initial`, look under
`patterns` for the declaration. After instantiation, query the worker
to see the value and frame.
For the `EmptyValue` family, `patterns` shows the `bind` that lets a
generic client use the generated constructor. Also look there for
table rows, interface members and provider declarations.

A declaration family lists imported types used in generated fields or
slots under `references`.
A name starting with `%` identifies an imported frame or state. If the
heading uses `%L` and `%R`, check these names to see which layout
each alias selects. For an open pattern like `%Tag{suffix}`,
`matchedImports` lists pairs of imported names and resolved types.
If `["TagByte", "%lib.Read"]` appears there, passing `Byte` selects
the frame `lib.Read`.

If a caller can select a static arm that omits the local `frame State`,
check `frames` for the provider’s layout too. A worker using
`%State` after the test can use either layout. With a default `S=State`,
`%S` keeps the provider’s layout in both arms.

A declaration keyword can come from a loop or a family operand. If an
operand selects `record` or `proc`, look in `patterns` for the written
heading. Check the type and frame inventories even if operands supply
`in`, `ok` or `err`. An operand can also supply `places` or `signature`.
For `{setting}: Row<Lane>` with `setting` set to `places`, check both
`Row` and `Lane` if a field, logical input or result takes that default.
An inline `pub form worker(x:word) => 0` can inherit the result type. For a
fixed array, also check the reported count, such as `Colors::*.len`.
In `proc name(item?) -> item`, the initially vacant result place can
inherit a type. Writing `item?:word` fixes its type. A bare physical
slot in `proc name(item) ok(=) err(=)` has no type to inherit.
For `..Colors:Lane` check the ordered labels
from `Colors`. A variable collection keyword also keeps its indented rows.

Look under `expansions` for each known nested fragment’s input modes,
types and names supplied by `..`. For `expand Worker_{key} out`,
`target` and `operands` identify the caller’s choice and what the
call passes. If two inputs default to the same name, switching from
one to the other can change the choice when the caller overrides it.
Check `name` on each known match for that helper’s inputs and defaults.
If the caller supplies the helper, even a private constant passed
through a syntax input can affect whether the client builds. Check
`constants` on the selected call and forwarded inputs.
With `syntax {book}=Left` and `static for book in [Right]`,
`expand Read(dst,x,{book})` passes the public input.
`expand Read(dst,x,book)` passes `Right`. For a width read
through that operand, inspect the corresponding catalog in `constants`.
If another syntax parameter can supply the same column name, check
the width for each possible selection, including caller overrides.
Follow an override through later selectors too. If `First` names
an earlier column with value `Left`, check `Ink_Left` for a catalog
selected by `Ink_{First}`.
Run `./vive api FILE` to review a fragment’s static bindings.
For `Bytes_{S}_{T}.bit_width`, look up the selected type in `aliases`.
One part can come from the input and the other from a later row. For a catalog
count like `Ink_{S}_{T}::*.len` or an emitted `word[Pair_{S}_{T}::Size]`,
check `constants` on the fragment, family or nested call that reads it.
For `expand op(dst,book::{tag})` with a caller-supplied `op`, the
call’s `constants` list the catalog and member choices together.
If the enclosing fragment selects `book::{tag}` in a static binding,
condition or loop, look for those choices in that fragment’s `constants`.
If the helper requires `word[N]`
and the caller supplies `Sizes::*.len`, the type shows that caller’s count.
If the caller can choose `Ink_{shade}::*.len`, check `constants` in
the expansion for each matching length. When substitution changes
an input type, compare `annotation` with `type`. For a default,
find the original expression by position in `defaults`. If earlier
arguments change it, the input’s `default` shows the new expression.
For a change to a type or a default, also check each input’s
`argument` when present. Two public inputs with the same default
can give different sizes when callers supply their own values.
For a typed input, `argument` shows which explicit operand must fit
the type, including a literal or a place in a generated worker.
For `x:&T, syntax T=Item`, look for the borrowed `Item` in the type
inventory even if the fragment’s file declares another type named `T`.
In `expand Give(dst,sizeof<Pair<{T},u8>>(),..)`, the full query
appears as one `argument`. Check the expansion’s `references` for
`Pair` and the type selected by `{T}`.
For a helper’s `place` or `static` input, look for an `argument`
that the public template accepted without requiring that mode.
Check `references` for the declarations behind names like `Item`
shared by two providers. If a static condition or loop
controls the requirement, look inside that arm’s `expansions` under
the fragment or generated worker’s `selections`. For a loop over
catalogs, each expansion pairs the input types and applied defaults
from one row. A call such as `expand Read(out,x,menu,menu.Price::Fee)`
can take the size of `x` from `menu` and pass the fee from the same
menu. Check `constants` on the fee if the helper uses it in a
default or requires it to fit a type.
For a family that declares `fn name(x:T)` with `T=Width`, look up
the defining file’s `Width` in the module’s type declarations.

If an imported function returns a type your file cannot name, both
queries show its declaring module. When that name is missing or
ambiguous, they show the chain of import qualifiers leading to it. For
example, `a.model.Item` and `b.model.Item` can come from different
files both named `types.vive`. To name either type in a declaration,
import it explicitly.

Give procedures and local closures names distinct from the types in
scope. With `type Tick = u16`, use `Tick(n)?` for the conversion
and a name such as `tick(n)?` for your function. Check types re-exported
by other files in the same module too. If an older call selected a
procedure with a type's name, rename the procedure and its callers
together.

A provider selected by `--core-library` can lack an import qualifier.
For a type from an unnamed `provider.vive`, the query shows
`provider.Ticket`. If two such providers share that name, it shows a
relative path such as `left/provider.vive::Ticket`.

For `fn`, the `parameters`, `success` and `failure` lists show
`&T`, `T[]` and `T[N]` as you would write them. The `frame` shows the
Core slot types and live places on each exit. To see how an imported
call borrows a result, query it from [the reader](../core/tests/integration/typed_modules/reader.vive).

```sh
./vive signature core/tests/integration/typed_modules/reader.vive --entry db.read_hit
```

The inputs are `map:&db.Index<T>` and `take hit:db.Hit<T>@map`.
The first success result is `value:&T@map`. The signature, context
and editor use the shortest visible type alias and keep the lender.
If only a dependency imports the type, these queries show its declaring
module. Import that module to name the type in an annotation.

An optional input has a `default` field with its exact decimal value as a
string. The positional call example omits optional trailing inputs. Run
`./vive signature core/std/leb128_read.vive --entry uleb64_prefix` to see
why `uleb64_prefix(src, offset)` uses `1` for both `bounded` and `minimal`.
A [result default](SYNTAX.md#give-success-results-a-default) shortens a
`return` inside the body. The caller still receives every success role.

The `binding` form introduces locals with `:=`. Use `assignment` with
`=` for places already in scope. Both propagate refusal with `?`.
If the procedure returns a taken input, `binding` suggests a fresh
name and `assignment` puts it back in the original place. To keep a result
that appears only in `failure`, use the `explicit` form. Try
`./vive signature std/utf8 --entry utf8_validate`. The binding names
the valid prefix length. With `if try invoke utf8_validate(src, n, width)`,
a refusal also gives you the length of the invalid sequence in `width`,
or zero for an incomplete suffix.
The [UTF-8 caller](../docs/agent-guide.md#validate-text-without-allocating)
returns those observations as ordinary words.

For a qualified signature splice such as `..right:Point`, the inputs and
both exit lists use the member names you can write in a call, such as
`right.x` and `right.y`.

For a physical module, `api` includes the entry slots and both exit clauses
of each public procedure and method. Equivalent grouped and individually
typed slots contribute the same frame to the fingerprint. For
`signature Load(out,code) ok(out:Value) err(code:Fault)`, the exits
name both types. Changing either alias from `word` to `u8` changes
the fingerprint of a file that exports the signature, its implementation
or a family that writes the same masks. A family generating a Core
header such as `proc name in out ok out:Value err =` also exposes
`Value`. A bound type parameter keeps an unrelated private alias
with the same name out of the inventory.
For instance, when a worker declares a type parameter called `Site`,
a literal `static for P in [S]` makes `{P}ite` refer to that parameter.
With a family input `Tags=[S]` and `static for P in Tags`, the input
supplies the prefix. Look in the inventory for the defining file's
declared type `Site`.
If a family binds a name such as `slice`, look under `patterns` for
literal dimensions and loans. With `slice=Item`, writing `slice<u8>`
selects `Item<u8>`. Writing `u8[]` still declares a slice of bytes.

Use `api FILE --entry NAME` to inspect the types reachable through one
public call. It prints compact UTF-8 JSON with sorted object keys.
For `pub fn raw<T:integer>(x:T):word => x.bits`, choose `--entry raw`.
The function lists `T` in `type_params`. Its `requires` list includes
both `integer` and `integerWidth`, so a widthless interval cannot call
it. Forwarding through a private helper carries the same requirement.
While editing, `signature FILE --entry raw` shows the written bound in
`type_bounds` without checking the body.
`run`, `build` and `emit-core` require a concrete entry. To run `raw`,
call it from a procedure such as `pub fn read(x:u8):word => raw(x)?`.
Selecting the open procedure for execution reports `S_ENTRY`.

If a call depends on a method or an override, inspect `bindings` too.
For example, a hidden method might accept only `<word,u32>`. If its
caller starts forwarding `<B,A>` instead of `<A,B>`, the `applications`
tuple and the fingerprint change, even though the `choices` stay the same.
You can also inspect fixed tuples forwarded by private helpers.
For a nested call, match a choice's `worker` to `caller` in the
next binding. A label such as `#1` names a private implementation
only within this report.
A choice that calls a foreign function without a `threadsafe` promise
lists `workerSafe` in `bodyExcludes`. A spawned call using that
choice can fail admission even when it has no type requirements.
If a caller also makes a synchronous call with a different tuple,
look for `workerSafe` in the spawned application's `requires`.
For an ambient callback, check the selected choices for `ambient`
in `bodyExcludes`. When a callback captures a slice, follow each
`retained` duty from `ifCaptured` to the method's `position`.
That position must be absent from `bodyDescriptorWrites`.
For a call with `permit`, compare a grant like `sync@1` with the
choice's `bodyEffects`. Slot 1 means the second input of the method,
even if a helper passes its own inputs in reverse order.
Check the [selection rules](spec/SPEC.md#methods-and-associated-types) and try the concrete caller
to confirm which implementation it uses.

The `domains` object gives integer bounds or storage. The
`nominals` array shows readable fields, ordered variant cases and whether
a caller can construct each type. It also gives `payloadNames` for
readable cases and `fieldDefaults` for public constructors.
`derive zero(n:17)` on a type with a readable field `n` gives
`"emptyValue":{"n":"17"}` for typed `..0`. A pair
such as `["limit","bounds"]` in `selections` means that `page.limit`
names `page.bounds.limit`. For `record Job order rank:word ticket:word`,
`order` contains only `rank`. Changing `ticket` leaves the shared
comparison unchanged. For a type you cannot construct, an entry
such as `"ord":["K"]` in `permissions` means the type supports
borrowed comparison when the argument for `K` does. The `layout` entry
lists the parameters that need an inline representation for `sizeof`
and `alignof`. Private storage can change the measured values.
`dropClobbersFP` tells you when disposal can change floating-point controls.
An empty list means disposal can do so regardless of the type arguments.
A nonempty list means any of those arguments can supply the effect.
The key is absent if no disposal declares such an effect. Look in
`aliases` for the resolved target of a `type` declaration and in
`packets` for named projections of a packed byte view. These details
affect the fingerprint. If a field named `key` has type `Tag<u8>`
for `type Tag<I> = word`, look in `fieldTypes.key` for `Tag<u8>`.
Changing the argument can change a caller's arithmetic width.
Omit `--entry` to see the whole file, including
its exported types and public `bytefields` in `byteLayouts`. If you
reexport `Item as T` from `firm` and a whole signature binds `<T>`,
look for `firm.Item` in roles that use the declared type and in
the type inventory. A role with type `T` uses the type parameter.
Vive chooses these labels for each procedure and signature separately.
If an import uses the current module's name as its qualifier, the
file review can show `app.vive::T` for a local type and `app.T`
for the imported type.

For `%Deque.capacity`, look in `frames.Deque`. The `slots` array
gives the storage kind at each position. `exposed` maps visible names
to zero-based positions. `states.capacity` lists live positions in
declaration order. If `model.vive` declares a private `frame Deque` and
publishes `signature Ready(%Deque.capacity)`, a file reexporting just
`Ready` reports the layout under `frames["model.Deque"]`. A family can
name this same layout or take a frame from the caller. With `--entry`,
the report includes only the layouts that the selected worker uses.

An exported type can carry methods even if the file offers no free
functions. If the owner publishes `Item_count` and a facade declares
`pub import model (Item as Cell)`, look for `count` in `methods.Cell`.
Write `x.count()?` on a `Cell`. If the facade also exports
`Item_count as read_count`, the method’s `entry` points to `read_count`
in `functions`. If a method lookup fails in an imported file, the
diagnostic uses a type name visible in that file. Check its imports
when the receiver’s name differs from yours.

If the function binds a host provider, inspect its `provider` field.
For `pub extern c threadsafe fn fetch(x:word) -> out:word = read_host`,
`leaf.external.symbol` is `read_host` and `mode` is `threadSafe`.
Dropping `threadsafe` changes the fingerprint and prevents a parallel
worker from calling that provider.

With `import units as u`, a public call can return `u.Item`.
`signature` uses that local spelling. When the file exports no name
for the type, `api` can show `units.Item`. Changing a private
qualifier leaves the fingerprint unchanged. A private import with
no type declarations does not reserve a filename prefix for types.

To inspect the installed library, use `std.search`. With the file spelling
`std/search.vive`, a local file in the working directory takes precedence.
Use `./std/search.vive` to require that file. This also applies to
`./dev signature`, mapped probes and their `--core-library` arguments.
The bundled lower bound takes a sorted `span` and a key.

<!-- vive:run -->
```sh
./vive signature std.search --entry lower_bound
```

`check`, `core-api`, `run` and the export commands use the same lookup.
For example, `./vive build-lib std.search --entry lower_bound -o search-lib`
builds a Linux library. To emit a source group, use
`./vive emit-core-exports std.words --entry total --entry count --bundle --output-dir word-exports`.
Both commands require a new destination and recheck which source the name
selects before publishing the manifest.

For a quick execution example, the
bundled `bits_expand_msb8` returns `1` when only the high bit is set.

<!-- vive:run -->
```sh
./vive run std/bit_unpack.vive bits_expand_msb8 128
```

Omit `--entry` from `signature` to see the procedures in `signatures` and any visible
input groups, declaration families and fragments in `templates`. Each template's
`public` field says whether its declaration carries `pub`. You can query a library
before instantiating anything.

```sh
./vive signature core/std/fold.vive --entry ViewFold
./vive signature core/std/insertion_sort.vive --entry SortBy
```

The suggested calls use only required arguments. `ViewFold` takes
`name Item State combine` and defaults `width` to `0`. `SortBy` has
`requires_body` set. Give it an indented [comparison](../core/std/README.md#sort-rows-or-indices-by-one-or-more-keys).
Query the file that imports the library to see which names are in scope.

`signature` shows a fragment’s own block placement in `control`.
For a forwarded block, inspect the helper in the file or package API.
For example, run `./vive api core/std/byte_layouts.vive`. Under
`templates.LECell.expansions[0].control`, the test `if size == width`
encloses `..body`. The [package guide](../core/design/packages.md)
explains how selection, exit and block entries refer to each other.

To look up a shared input group, run
`./vive signature core/std/owned_hash_map.vive --entry ReadMap`.
The `splice` form shows what to put in the header. Each parameter gives
its mode, resolved type and any literal default. A parameter with
`opens` names the fields it brings into the body. An empty list opens
all fields. A nested or indexed selection gives its `path`. For example,
`row.left(n):&Pair` opens `n` at `row.left`. Selecting `row.left.n`
directly gives that full path and `binds` the name `n`.
For a published whole signature, use the suggested `header`.
The report includes the type parameters, both exits, physical frame,
`result_defaults` and `cold` hint. A local `signature` takes precedence
in headers that follow it.

For [grouped inputs](../core/examples/page_log.vive), the suggested
call uses `pages(..previous, ..current, page_size)`. The parameter
list spells out each input, such as `previous.stride`, and uses
those same paths for loan sources. The `frame` lists the underlying
Core slots for debugging.

For a generic frame procedure, quote a specialization such as `'take_payload<word>'` to inspect the concrete places. In the [frame example](../core/tests/integration/source_forms/frame_places.vive), `split` publishes two words on success and just `low` on refusal. Its caller branches with `invoke split(out, low, high) -> accepted, missing;`. [Physical frame reference](spec/SPEC.md#physical-frame-procedures)

```sh
./vive check core/tests/integration/source_forms/frame_places.vive
./vive run core/tests/integration/source_forms/frame_places.vive tagged 32
```

The reference call returns `{"status":"ok","result":2}`. A package query
accepts the source directory or the root `.vpkg` archive. Ask for a generic
procedure by name, without type arguments. For the [map provider](../core/std/map.md#import-the-module),
`./vive signature store.vpkg --entry store.payload` shows type parameter
`T` and result `value:&T@map`. For a procedure declared at package
scope, use its plain name even if the package also has named modules.
The query also describes public logical calls and
[published templates](../core/design/packages.md#publish-source-templates).

If the module name has dots, select the procedure with its full name.
For example, `./vive signature core/std --entry std.map.get` suggests
`map.get<K,V>(map, query)` for a caller that says `import std.map;`.
With `import std.map as table;`, call `table.get` instead.

```sh
./vive signature surface/tests/inference/package-numeric-schemes/library --entry extrema.maximum
```

The report suggests `import scheme_library.extrema as extrema;` and `extrema.maximum(a, b)`, with the same type parameter `T` for both arguments and the result. [Mix Surface and Core in a package](../core/design/packages.md#mix-surface-and-core-procedures)

## Check a Core provider

A Surface declaration can bind an operation implemented by a Core library. A [standard module](../core/std/modules.md) imports its dependencies. On a standalone file, repeat `--core-library FILE` to select multiple providers for `check`, `api`, `signature`, `run`, `build`, `emit-core` or `emit-core-export`. First check the source bindings, then emit the callable procedure and check its graph in Core.

```sh
dir=surface/tests/libraries/multi-output
out=$(mktemp -d)
./vive check "$dir/program.vive" --core-library "$dir/provider.vive"
./vive emit-core-export "$dir/program.vive" --core-library "$dir/provider.vive" \
  --entry direct --output "$out/direct.vive"
./vive check "$out/direct.vive"
```

The first command checks `triple` against the provider declaration. The final command checks the emitted client and its calls. Keep the output in place while checking it because its provider imports are relative to the destination. The compiler quotes paths containing spaces or comment markers, as in `import "my files/provider.vive"`. To exercise the result in a host, follow the [multi-output example](tests/libraries/multi-output/admission/CANDIDATE.md) and [test guide](TESTING.md).

## Compose resource and value modules

The [composition client](tests/modules/composition/entry.vive) imports a
[box library](tests/modules/composition/boxes.vive). Try both entries.

```sh
dir=surface/tests/modules/composition
./vive run "$dir/entry.vive" --entry consume --inputs 12
./vive run "$dir/entry.vive" --entry observe --inputs hex:0109 2
```

`consume` transfers two boxes to `finish` and returns 12.
`observe` converts the tagged result of `compute` into two scalar
outputs. It returns `[0,4]` because the library adds `1 - 3` and
`9 - 3`. Try `hex:ff 1` to get the error value `[1,0]`. With
`hex:07 3` the window exceeds the input, so the call refuses before
entering `add`.

Follow the [native disposal order](design/owning-module-contracts.md),
[transfers through nested records](design/owning-call-arguments.md)
or [a loan into an imported collection](RESOURCES.md#follow-two-owners-through-a-lookup).

## Call the frontend from a tool

The installed compiler supports both commands below as `vive request` and `vive serve`. In a source checkout, `./vive request` reads one JSON object from stdin. `./vive serve` reads one object per line and writes one response per line until stdin closes. Each request supplies its own path and options. Each response is compact UTF-8 JSON with sorted object keys and a `result` or an `error` field. Check the field on every line of a persistent session.

Set `source` to the unsaved entry text. It must be a string. When
you omit it, a file or context query looks in `files` under the
requested path, then its basename, then the resolved file path
before reading from disk. For example, if `path` is
`/project/app.vive`, the query can use `files["app.vive"]`. A
dotted name such as `std.bit_count` selects the installed module.
Editing its text preserves its name and resolves relative imports
beside the installed file.

For dependency edits, use absolute paths or keys relative to the
entry directory. This applies to edited indirect imports and providers too.

Use `authoring-parse` for an outline of the entry's declarations
and body spans while a body still has errors. It uses the same
entry text. To check the indentation of a replacement body alone,
use `authoring-fragment` with the body in `source`.

The edits apply to one request. If the source is invalid,
`error.token` gives the token at the reported site when available.
When you compile emitted Core separately, its imports refer to
files on disk.

If Core refuses a captured frame, the Surface command exits 2 with `status` set to `rejected`. Read `diagnostic.message` and any `source`, `line` or `column` inside `diagnostic`. A Core refusal has code `S_CORE_REJECTED`. The phase is `core-admission` for a checked frame and `core-declarations` for a provider query. In `request` and `serve`, these fields are inside `error`.

An unresolved imported file reports `S_IMPORT` at the import in a normal source request. In an external `core-api` declaration query, process status 65 identifies a rejected source. A failed tool invocation or a query that could not read its inputs reports `tool-error` with exit 3 and a top-level `message`. A session stays open after either failure.

Use `check` to verify the source. Use `api` to read its checked public contract. For `api` and `signature`, omit `entry` for the whole module. An explicit selector must be a string or the service returns `S_ENTRY`.

```sh
printf '%s\n' '{"operation":"api","path":"surface/spec/examples/sum.vive","entry":"sum_to"}' | ./vive request
```

For `run`, `build` or `emit-core`, set `entry` to a string or omit it to call `main`. Pass arguments in the `inputs` array. Omit it or send `[]` for a call with no arguments. Other JSON types, including `null`, return `S_ENTRY` for the selector or `S_INPUT` for the arguments.

Select external procedure providers with `"providerFiles":["first.vive","second.vive"]`. As with `--core-library`, relative provider paths start in the compiler’s working directory. [Two-provider example](tests/component/test_provider_export_groups.py)

If the source imports `Item as T` from `hue`, look for `hue.Item`
inside an emitted declaration with a type parameter named `T`.
The bare `T` there refers to the parameter.

Set `outputDir` to the directory where you will write the generated Core. Imports are relative to that directory. If you omit `outputDir`, they are relative to the compiler’s working directory. The same rule applies when `emit-core-export` prints Core to stdout. To write it elsewhere, use `-o path/to/entry.vive`.

A `run` request invokes the checked procedure and returns the observation.
Set `"observationOnly":false` to include its callable Core source.
A `build` request includes the executable's Core source by default.
Set `"observationOnly":true` to return just the build result.

Whenever a request returns Core source, it includes `mappings` by default.
Set `"includeMap":false` to skip collecting them and omit that field.
The Core text, selected entry and observation stay the same.

On the command line, `run` and `build` omit the map unless you supply
`--map PATH`. Running `run FILE --entry NAME --inputs VALUE... --map PATH`
saves the same map as `emit-core-export FILE --entry NAME --map PATH`.

<!-- vive:run -->
```sh
printf '%s\n' '{"operation":"run","path":"surface/spec/examples/sum.vive","entry":"sum_to","inputs":[11],"observationOnly":true}' | ./vive request
```

```json
{"result":{"observation":{"result":66,"status":"ok"}}}
```

For a value-module `measure` request, `lowerNs` includes rendering the callable export and its source map. `coreBytes` gives the UTF-8 size of that export for each round.

In repository tools the Python client reuses a `serve` process and returns the unwrapped result. A rejected source raises `Diagnostic`. For a token error, read `code`, `token.source`, `token.line` and `token.column`. File names may contain colons. A failed tool request raises `RuntimeError`. [Protocol](../core/Vive/Surface/Driver/Protocol.lean) · [Tool client](tools/native_frontend.py) · [Checked edits](EDITING.md)

```python
from surface.tools.native_frontend import request

api = request("api", path="surface/spec/examples/sum.vive", entry="sum_to")
print(api["domains"]["Count"]["bounds"])  # [0, 20]
```
