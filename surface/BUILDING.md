# Build and export Surface programs

Use `./vive build` to turn a call with known inputs into a standalone executable. To supply arguments at runtime, build a package or export a callable function. The examples below follow [the same sum function](spec/examples/sum.vive) through all three representations, from Surface source to checked Core to native code.

The examples use files from the repository. Run `./dev build` and follow the [Surface quick start](README.md#start-here), or install the [Python wheel](../python/README.md) and use `vive` in place of `./vive`. Native builds need a C compiler and linker. Run `vive build-lib --help`, `vive core-api --help` or `vive emit-core-exports --help` for their options. External Lake queries and [migration from draft 491](../docs/migration.md) require a checkout. See the [CPU target matrix](../docs/spec/CPU.md#supported-targets) for deployment.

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
| A Surface module and its imports | `./vive surface check FILE` | JSON gives the source profile and `core_admission`. A value module can pass before lowering. |
| A client with an explicit Core provider | `./vive check FILE --core-library LIB` | The Surface driver checks the bindings and reports `core_admission`. |
| A package, manifest or archive | `./vive check PROJECT` | The package driver checks the project and its dependencies. |

If a standalone client reports a missing provider, pass its Core library with `--core-library FILE`. For example, the [private forwarding client](tests/operations/split/forwarding-candidate.vive) reports `S_LIBRARY` at `finish` without its [owned-read provider](../core/bench/resource/owned-read/protocol.vive). The [resident lookup](RESOURCES.md#follow-two-owners-through-a-lookup) shows a client and its provider together.

Use `run FILE --entry NAME --inputs VALUE...` to call a Surface entry. Supply arguments in declaration order. A scalar result appears in `value`. A trap sets `status` to `trap` and exits 1. For `surface run PROJECT`, list the file under `sources` in a named `[[module]]` and use `--entry module.name`. A separate interface is optional. See [module declarations](../core/design/packages.md#mix-surface-and-core-procedures) for the manifest. An ordinary [package call](../core/design/packages.md#build-and-run-an-application) takes the physical arguments and reports `result`.

`run FILE NAME VALUE...` runs a Core procedure. Pass integers, `true` or `false` for Booleans, `hex:0123` for bytes and `span:10,20` for words in argument order. Read `status` and `result` even when the command exits 0. A single result is an integer, including 0 or 1 for a Boolean. Zero or several results form an array. Completed byte edits appear in `mutableBytes` on either exit. See [named results](../core/bench/host-results/README.md#compare-success-refusal-and-fault). Name `main` when passing inputs to it. With no inputs you may omit its name. A [service entry](../core/spec/SPEC.md#reference-execution-options) reports `rows`.

For an `f32` or `f64` procedure slot, file and project calls accept a decimal such as `-1.2e+3` or `bits:WORD`. Results carry the unsigned IEEE bits. Write `-0.0` to pass negative zero. In a JSON array, quote `"-0.0"` or use a string such as `"bits:0x80000000"` for `f32`. [Floating calls](../core/design/ieee/README.md#call-a-floating-procedure)

For example, the input 21 exceeds the [sum function’s domain](../docs/first-program.md#trace-the-loop). The typed call traps. Here is the same input at the Core boundary.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive sum_to 21
```

```json
{"status":"err","result":null}
```

Use `./vive surface` or `./vive core` before a file command to select the driver explicitly. The dedicated `./surface/vive` launcher runs the same Surface driver. The checkout’s [arithmetic research control](../docs/numeric-control.md) requires `./vive numeric`.

## Pass inputs to an entry

For a value function, pass decimal integers and `true` or `false`. Type large integers directly. The JSON result uses a decimal string when its magnitude exceeds 2⁵³ − 1.

<!-- vive:run -->
```sh
./vive run surface/tests/numeric/signed/source.vive --entry add --inputs -9223372036854775808 1
```

```json
{"status":"ok","value":"-9223372036854775807"}
```

Use `hex:` followed by byte pairs for `Bytes` and `span:` followed by comma-separated decimal words for `Words`. If the prefix is wrong, the diagnostic names the parameter and expected prefix. A value function can borrow these inputs and return a scalar, record or alternative. This [word-span function](std/words.vive) returns their sum.

<!-- vive:run -->
```sh
./vive run surface/std/words.vive --entry total --inputs span:2,3,5
```

```json
{"status":"ok","value":10}
```

For `edit data:Bytes`, the observation also contains `mutableBytes`, one array per editable input in argument order. A trap can leave earlier writes in those arrays. When you bind inputs for `build` or `emit-core`, use scalar arguments and a single scalar result.

The same input forms work for framed procedures. This [procedure](../core/spec/examples/borrowed-fields.vive) reads the same six bytes at offset 0 in both byte orders.

<!-- vive:run -->
```sh
./vive run core/spec/examples/borrowed-fields.vive --entry field_pair --inputs hex:000100000000 0
```

```json
{"status":"ok","result":[4294967296,256],"value":[4294967296,256]}
```

For a framed procedure, `value` repeats the physical `result`. Check `status` even when the command exits 0. For example, `--inputs hex:00 0` is too short for the read. It returns `{"status":"err","result":null,"value":null}`.

In a [mixed file](../core/tests/integration/typed_modules/mixed.vive), the selected declaration determines the format. The value function `round` converts the next integer back to `Temp`, whose upper bound is 9. With input 9 it traps. The framed caller `test` propagates the refusal on its `err` exit.

<!-- vive:run exit=1 -->
```sh
./vive run core/tests/integration/typed_modules/mixed.vive --entry round --inputs 9
```

```json
{"status":"trap"}
```

Typed file and package calls also accept one JSON array. The same inputs are `--inputs '["hex:000100000000",0]'`. In a JSON array for a value function, quote integers whose magnitude exceeds 2⁵³ − 1.

If an argument cannot be parsed, `S_INPUT` identifies its position after `--inputs`. If the count is wrong, the diagnostic lists the parameters in order and shows how many values you supplied. Each record or alternative counts as one input. A value function names the parameter or record field when a scalar has the wrong type. An invalid word or view in a framed call also reports `S_INPUT` at the selected declaration. These errors exit 2 before running a call, emitting Core or building an executable.

## Read a record or tagged result

A typed file call returns a copyable record as an object with named fields. For a `Result` or named sum, `tag` gives the constructor and `payload` lists its active values. An alternative without arguments has an empty payload.

<!-- vive:run -->
```sh
./vive run surface/tests/records/outcomes/public/packets.vive --entry make_result --inputs 7 true
```

```json
{"status":"ok","value":{"tag":"Ok","payload":[{"left":7,"ready":true}]}}
```

With `--inputs 7 false`, the same function returns `{"status":"ok","value":{"tag":"Err","payload":[0]}}`. With `--inputs 18 true`, the conversion to `Count` exceeds its upper bound of 17. The command reports `{"status":"trap"}` and exits 1.

To pass a copyable record or alternative as an argument, give `--inputs` the same JSON object you would read from `value`. Use the declared field names in any order. A `payload` array follows the constructor’s argument order. Quote large integers inside these objects as you would in a JSON input array.

<!-- vive:run -->
```sh
./vive run surface/tests/records/outcomes/public/packets.vive --entry copy_result \
  --inputs '{"tag":"Ok","payload":[{"ready":true,"left":7}]}'
```

```json
{"status":"ok","value":{"tag":"Ok","payload":[{"left":7,"ready":true}]}}
```

## Call a package function by its declared types

Use `signature PROJECT` to find the qualified name. An unknown name reports `S_ENTRY` on stderr and exits 2. This [package policy](../core/tests/integration/packages/mixed/policy.vive) returns a `Bool` after reading a word.

<!-- vive:run -->
```sh
./vive surface run core/tests/integration/packages/mixed --entry packet.valid --inputs hex:01000000 0
```

```json
{"status":"ok","value":true}
```

If a value function takes or returns an owner, a typed file or package call reports `S_ENTRY` at the declaration. Write a public function that keeps ownership inside Vive and returns a copyable result. The [vector client](../examples/stdlib/vector.vive) acquires and releases a vector in `run`.

Records and alternatives use the same JSON forms as file calls. A package function can map its two physical exits to two constructors. Both return a tagged value. An input outside its declared range traps before the call. A malformed value produces an `S_INPUT` diagnostic on stderr and exits 2. A packed header retains the implementation’s source location.

In the same package, `packet.accept` is a framed procedure that calls `packet.valid`. As in a file, its `value` repeats the physical `result`. Both `ok` and `err` exit 0 and retain any byte edits. Use `run PROJECT` to inspect the raw carriers of either declaration.

<!-- vive:run -->
```sh
./vive surface run core/tests/integration/packages/mixed --entry packet.accept --inputs hex:01000000 0
```

```json
{"status":"ok","result":1,"value":1}
```

## Build a fixed-input executable

`run` executes a checked call in Core Reference without creating temporary files. `build` generates C for that call and invokes the host compiler (`CC`, default `cc`). The driver links the system math library for operations such as square root. The inputs become part of the program. Set the output path with `-o` or `--output`. Its parent directory must exist. The compiler stages the build there and replaces the destination only on success. Calling the binary again repeats the same calculation. File imports keep their original targets even if the project directory contains spaces.

<!-- vive:run -->
```sh
out=$(mktemp -d)
./vive build surface/spec/examples/sum.vive --entry sum_to --inputs 20 -o "$out/sum" >/dev/null
"$out/sum"
```

```json
{"status":"ok","rows":[{"bank":0,"next":0,"word":210,"receipts":[],"saved":[]}]}
```

The binary prints Core's observation. Its first row holds the result word, 210. The Surface `run` command decodes that row into the `value` field. Use `emit-core` with the same `--entry` and `--inputs` to inspect the program before native compilation. For a command-line application with runtime arguments, use the [package driver](../core/design/packages.md#build-and-run-an-application). The [key-value server](../examples/durable-kv/README.md) includes a manifest, client and shutdown instructions.

Add `--debug` to step through the original files and imported calls. It
selects `-O0`. Use `--debug-info` to keep the selected `--opt` level
and include source locations. The compiler may fold an entire call
with constant inputs. See [native debugging](../core/design/debugging.md#step-through-an-imported-call).

## Build a service with no inputs

An executable `main` starts with vacant slots. It can return several
words, release all its owners and return nothing, or report protocol
receipts. Check it with `./vive check-exe FILE` and use `./vive run FILE`
for the Reference observation. Build it with `./vive build FILE -o PROGRAM`.
The build reports profile `frame` when the entry supplies its own
executable frame and `scalar-0` for a generated scalar caller.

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

The client prints `55` and `210` on separate lines. Read payload fields only when `ok` is true. For a function returning a Surface `Result`, a successful call can carry the tagged `Err` alternative. A trap sets `ok` to false.

A framed entry can call procedures in other files. For example, building [`compute`](../core/tests/integration/tooling/entry.vive) follows two imports to [`increment`](../core/tests/integration/tooling/arithmetic.vive). Keep the imported files in place until the build finishes.

The output directory must be new, with an existing parent. It contains `libvive.so`, the C header, `api.json` and license notices. Wait for `manifest.json` before reading the bundle. The builder publishes it last, after rechecking the source and any provider. A single entry defaults to the C symbol `vive_entry`. With `--export-name`, use an ASCII C identifier beginning with `vive_`.

To publish several entries, pass distinct public names to `--entries`. The bundle adds an umbrella `vive.h`, per-entry headers and APIs, and the ordered symbol mapping in its manifest. For either form, `nativeC export-many` checks the entire generated Core module before emitting the selected entries.

```sh
out=$(mktemp -d)
./vive build-lib surface/tests/build/library-group/plain.vive \
  --entries increase flip choose at -o "$out/lib"
```

Bundled value modules select their Core providers automatically. The builder stages all selected providers together. A relative import can refer to a file in that same provider tree. A project copy of a module takes precedence over the bundled file and does not select a provider. Pass `--core-library FILE` to replace the whole selection with your own provider. Try the [two bundled providers](tests/build/library-provider-group/README.md#build-with-bundled-providers) or [explicit provider](tests/build/library-provider/README.md) examples.

The running Surface compiler checks and reloads the providers by default. To run a separate declaration query, use `--core-query interpreted` or `--core-query compiled`. Setting `--lake PATH` or `LAKE` also selects a separate query and defaults to interpreted mode.

Staging preserves namespace directories. If a provider imports `util.a` and that value module imports `util.b`, both files stay under `util/` even when they share a folder with the provider. The builder copies bundled modules into a private installation for checking and native emission. You can point the tools at a different trusted checkout by setting `VIVE_LIBRARY_ROOT` to the directory containing `surface/std` and `core/std`. Local imports still take precedence.

Use `--opt s` for size optimization and `--link-layout compact` for the compact ELF layout. See the [single-entry](tests/build/library/README.md), [group](tests/build/library-group/README.md) and [compact-layout](tests/build/compact-layout/README.md) examples for independent C callers and the profiles they exercise.

## Export runtime inputs

Use `emit-core-export` to inspect or compile a procedure with runtime inputs. Its `--map` file records the exported name in `core_entry` and the originating Surface locations in `mappings`. Use `core_entry` when passing generated files to Core tools.

```sh
out=$(mktemp -d)
./vive emit-core-export surface/spec/examples/sum.vive --entry sum_to \
  --output "$out/sum.vive" --map "$out/sum.map.json"
./vive check "$out/sum.vive"
entry=$(python3 -c 'import json, sys; print(json.load(sys.stdin)["core_entry"])' < "$out/sum.map.json")
./vive export "$out/sum.vive" "$entry" vive_sum_to > "$out/sum.c"
```

`sum_to` is the Surface name, `surface_export` the emitted Core name, and `vive_sum_to` the symbol selected for C. Here `nativeC export` emits `bool vive_sum_to(uint64_t x0, uint64_t *result)`. On success it writes the result and returns true. A trap returns false and leaves the output untouched. A successful Boolean false writes zero and returns true. The [direct export contract](CORE_INTERFACE.md#direct-runtime-scalar-export) covers structured results, and the [native manual](../core/tools/native.md) covers C and Rust bindings.

For a framed procedure, `emit-core-export` keeps its name. A caller importing the generated file sees the same published type names, field access, constructor defaults and `derive zero` initializers. To add a forwarding entry, pass `--export-name` with a fresh [Core name](spec/SPEC.md#s-export-001). For standalone `emit-core` or `build`, choose a concrete scalar procedure. To bind a generic procedure, call it from a concrete wrapper. The generated entry is `main`. When copying a local `main`, the compiler renames it and its calls. If an import publishes `main`, rename it or make it private in the provider.

Supply values for the live word slots in order. The single vacant word can appear anywhere and can get its type from an exit. For `in left:word r right:word ok left r:word right err left right`, `--inputs 3 15` sets `left` to 3 and `right` to 15. [Example](tests/component/test_named_exports.py)

The generated `main` carries the worker's protocol grants and preserves its result on each exit. For a [channel service](../core/tests/integration/linked_calls/service.vive), run `./vive run FILE` on the emitted file without an entry argument. Core supplies the initial grants and reports the channel activity and result rows. A callable host entry cannot supply these grants.

Some frames need their defining file. For example, [`slice_match.vive`](../core/std/slice_match.vive) can call a private helper in a sibling file. Its export imports the original file, so keep that file and its dependencies in place. An export containing just an import has no new instructions to map. Select the original procedure by name with Core's `run` or `export` command.

For a [private duty](tests/operations/retire/README.md) or [operation](tests/operations/split/README.md#private-source-forwarding), `emit-core-unit --entry NAME --map FILE` records `surface_NAME` in `core_entry`. Use that name to inspect the generated procedure. It stays private to its module.

For several public procedures, use `emit-core-exports` with a repeated `--entry` and a fresh `--output-dir`. Add `--bundle` to generate one importing Core module. The manifest lists the Core entry names and map files. Each export supports `--calls inline`, `shared` or `auto`. See [call sharing](CALL_SHARING.md) to interpret the selection.

A module can export both value and place procedures. Select a replacement for the bundled providers with `--core-library FILE`. In both `emit-core-exports` and `build-lib`, `--core-library std/utf8` looks for `std/utf8.vive` in the current directory before selecting the installed Core file. Use `./std/utf8.vive` to require the local file. The exported Core refers to the selected files by paths relative to the output directory. A bundle also refers to the original module. Keep these sources available when compiling the exports.

If an export still imports Surface modules, each module infers its providers from the active installation. This also applies to a value entry that imports a module with place procedures. To use another SDK directory, select the providers explicitly when emitting the export. For example, pass `--core-library std/utf8` for a UTF-8 client. For several providers, select a file that imports each implementation by relative path. All paths to a shared module must use the same selection.

A bundled value module selects its Core providers automatically. Use `--core-library FILE` to select your own provider for the whole group. Keep the provider files in place after emission. The generated Core imports them by relative path, and the manifest records their `provider_revision` separately from the Surface source `revision`.

This example exports both bounds of a sorted search. The second entry returns the index after the last 3.

<!-- vive:run -->
```sh
d=$(mktemp -d)
./vive emit-core-exports std.search --entry lower --entry upper --bundle \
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

Use `api` for a module's public contract and `signature` for a callable name visible from the caller's file. The latter includes private helpers and imported names. In an indented procedure the query reads headers before lowering the body, so it works while you are writing the caller. Scalar modules report checked types, including inferred signatures. [File query example](README.md#find-how-to-call-a-procedure)

For value functions, the file query uses local type names and the shortest
visible qualifier for imported types. In [the module fixture](tests/modules/fixtures/entry.vive),
`again.bump` takes `u.N` and returns `Result[u.N,u.E]`. Both imports name the
same module. The value API and structured context retain qualified nominal
identities. If the caller has no visible spelling for a type, the signature
also keeps that identity.

A [mixed module](../core/tests/integration/typed_modules/mixed.vive) can call
value functions and logical procedures in the same file. Run
`./vive signature core/tests/integration/typed_modules/mixed.vive` to see
`round(x)` with its checked `Temp` input and result, and `y := next(x)?` with
its logical `word` places. Use the visible qualifier for an imported name.
For example, in [the reader](../core/tests/integration/typed_modules/reader.vive),
query `--entry db.round_trip`. Internal linker symbols are omitted.
A query for `db.read_hit` shows `ref<db.Index<T>>` and `db.Hit<T>@map`.
For place procedures, `signature`, `context` and the editor use the
shortest visible type alias and keep the declared lender, here `map`.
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
typed slots contribute the same frame to the fingerprint.

To inspect a library directly, use the spelling from the import. A
local `std/search.vive` in the working directory takes precedence.
Use `./std/search.vive` to require that file. This also applies to
`./dev signature`, mapped probes and their `--core-library` arguments.
With the bundled libraries, these commands select the value function
over `Words` and the Core procedure over a `span`, respectively.

<!-- vive:run -->
```sh
./vive signature std.search --entry lower
./vive signature std/search --entry lower_bound
```

`check`, `core-api`, `run` and the export commands use the same lookup.
For example, `./vive build-lib std.search --entry lower -o search-lib`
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

To look up a shared input group, run
`./vive signature core/std/owned_hash_map.vive --entry ReadMap`.
The `splice` form shows what to put in the header. Each parameter gives
its mode, resolved type and any literal default. A parameter with
`opens` names the fields it brings into the body. An empty list opens
all fields. The query lists published groups. A local `signature` takes
precedence in headers that follow it.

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
`T` and result `value:ref<T>@map`. For a procedure declared at package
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

A Surface declaration can bind an operation implemented by a Core library. A [bundled value module](std/README.md#choose-a-module-and-provider) selects its provider automatically. For your own provider, pass `--core-library FILE` to replace that selection. First check the source bindings, then emit the callable procedure and check its graph in Core.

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

The [composition example](tests/modules/composition/entry.vive) imports a [box library](tests/modules/composition/boxes.vive). `consume` opens two boxes and transfers them to `finish`. It returns a scalar, so you can use `run`. `compute` takes a byte view and returns a tagged result, so export it with runtime inputs.

```sh
dir=surface/tests/modules/composition
out=$(mktemp -d)
./vive run "$dir/entry.vive" --core-library "$dir/provider.vive" --entry consume --inputs 12
./vive emit-core-export "$dir/entry.vive" --core-library "$dir/provider.vive" \
  --entry compute --output "$out/compute.vive"
./vive check "$out/compute.vive"
```

The scalar call returns 12. Read `compute` alongside `boxes.add` to trace how a `view` permits a read, an `edit` permits a write, and a `take` transfers ownership. `using keep` and `using replace` determine which error survives cleanup when an operation fails. The caller closes its boxes explicitly on success. [Ownership rules](spec/SPEC.md#ownership-and-finalization) · [Resource protocols](RESOURCES.md)

For aggregates, see `throughPair` and `throughBatch` in the same example. For nested tagged results, see [map removal](tests/modules/composition/removal.vive). For a borrowed field whose lifetime is tied to its parent, follow the [resident lookup](tests/modules/composition/resident.vive) and its [provider](tests/modules/composition/resident-provider.vive).

## Call the frontend from a tool

The installed compiler supports both commands below as `vive request` and `vive serve`. In a source checkout, `./vive request` reads one JSON object from stdin. `./vive serve` reads one object per line and writes one response per line until stdin closes. Each request supplies its own path and options. Each response has a `result` or an `error` field. Check the field on every line of a persistent session.

Set `source` to the unsaved entry text. In `files`, map dependency paths to their unsaved text. Include edits to indirect imports, such as a value module reached through a framed caller. For physical imports and provider files, use absolute paths or paths relative to the entry directory. Checking, `run` and `build` use those edits for the current request only. If an edit has a syntax error, `error.token` reports the token at the diagnostic location in the edited text when one is available. If you compile emitted Core separately, its imports still refer to files on disk.

If Core refuses a captured frame, the Surface command exits 2 with `status` set to `rejected`. Read `diagnostic.message` and any `source`, `line` or `column` inside `diagnostic`. A Core refusal has code `S_CORE_REJECTED`. The phase is `core-admission` for a checked frame and `core-declarations` for a provider query. In `request` and `serve`, these fields are inside `error`.

If your script used exit 3 and the top-level `message` for frame errors, handle exit 2 and `diagnostic.message` as well. An I/O error during frame capture or a failed tool invocation still reports `tool-error` with exit 3. A session stays open after either failure.

For `run`, `build` or `emit-core`, set `entry` to a string or omit it to call `main`. Pass arguments in the `inputs` array. Omit it or send `[]` for a call with no arguments. Other JSON types, including `null`, return `S_ENTRY` for the selector or `S_INPUT` for the arguments.

```sh
printf '%s\n' '{"operation":"api","path":"surface/spec/examples/sum.vive","entry":"sum_to"}' | ./vive request
```

Set `outputDir` to the directory where you will write the generated Core. Imports are relative to that directory. If you omit `outputDir`, they are relative to the compiler’s working directory. The same rule applies when `emit-core-export` prints Core to stdout. To write it elsewhere, use `-o path/to/entry.vive`.

The `emit-core`, `emit-core-export`, `emit-core-unit` and `export-group` requests return `mappings` by default. Set `"includeMap":false` to skip collecting them and omit that field. The Core text and selected entry stay the same.

For `run` and `build`, set `observationOnly` to return the observation without generated Core text or mappings. A plain command uses this option unless you ask for a source map.

For a framed or mixed file, `run` invokes the checked procedure directly. Set `"observationOnly":false` to include its callable Core source and mappings. On the command line, `run FILE --entry NAME --inputs VALUE... --map PATH` saves the same map as `emit-core-export FILE --entry NAME --map PATH`.

<!-- vive:run -->
```sh
printf '%s\n' '{"operation":"run","path":"surface/spec/examples/sum.vive","entry":"sum_to","inputs":[11],"observationOnly":true}' | ./vive request
```

```json
{"result":{"observation":{"status":"ok","value":66}}}
```

For a value-module `measure` request, `lowerNs` includes rendering the callable export and its source map. `coreBytes` gives the UTF-8 size of that export for each round.

In repository tools the Python client reuses a `serve` process and returns the unwrapped result. A rejected source raises `Diagnostic`. For a token error, read `code`, `token.source`, `token.line` and `token.column`. File names may contain colons. A failed tool request raises `RuntimeError`. [Protocol](../core/Vive/Surface/Driver/Protocol.lean) · [Tool client](tools/native_frontend.py) · [Checked edits](EDITING.md)

```python
from surface.tools.native_frontend import request

api = request("api", path="surface/spec/examples/sum.vive", entry="sum_to")
print(api["domains"]["Count"])  # [0, 20]
```
