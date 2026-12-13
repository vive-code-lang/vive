# Surface-to-Core interface

Surface decides what an expression means, which declarations it can see and which values a call may borrow, change or consume. Lowering makes those decisions explicit in **Core declarations**. Each procedure has a frame that names its input and output places, an instruction body and a contract for each ordinary exit. Core checks the linked declarations against those contracts. Its reference interpreter and native compiler both start from the checked graph. [Surface admission rule](spec/SPEC.md#vc-015) · [Core admission rule](../core/spec/SPEC.md#vc-015)

## Boundary and entry paths

A packed view such as `bytes<u24be>` keeps its layout in the Core
signature and in a saved declaration interface. A prototype with a plain
`Bytes` parameter cannot bind that packed input. Surface translates packed
element indices into byte offsets.
A named layout such as `packed Packet words:u32le tag:u16be[3]` also
keeps its name across calls. `p.len` counts bytes, `p.words.len` counts
complete four-byte words, and `p.tag` reads two bytes at offset 3.
Core byte instructions and the C ABI still count bytes. The view borrows
the original storage. Loop analysis and native bindings use the same
read or edit permission as the underlying byte descriptor.
[Reads, writes and incomplete fields](spec/SPEC.md#read-and-write-packed-fields)

A host table exposes the same input modes as a Vive call. An editable
owner goes back to the caller on success or refusal. A taken owner
leaves a vacant input on either exit. See the [C and C++ equivalents](../core/design/packages.md#transfer-a-mobile-value-to-a-host-method).

For native storage, `initialize via producer` lowers to
`region construct - via producer`. Core checks the producer's shared
input and fresh result. The [provider](../core/design/packages.md#keep-one-value-at-a-stable-address)
supplies vacant, aligned storage that cannot overlap the input.

The callable bound `!{spawn}` follows both exits in Surface and the `err`
clause in Core. It introduces no places. A call through an interface keeps
the declared bound even if the selected implementation needs less authority.
[Worker launch authority](../core/spec/SPEC.md#worker-launch-authority)

A fresh owner result is vacant on entry and refusal. On success
it lives independently of the receiver. Returning a reference tied
to `@self` instead keeps the ownership in the receiver.

Start with the caller. The source of its signature determines where to look when an argument, result or refusal goes to the wrong place.

| What you’re compiling | Where the frame comes from | Where to trace it |
| --- | --- | --- |
| A value function in a standalone Surface module | Surface resolves its imports, checks the function and assigns places for its parameters, results and temporaries. An explicit export selects a root and its reachable helpers. | [Module admission](../core/Vive/Surface/Frontend.lean) · [export selection](../core/Vive/Surface/Program.lean) · [procedure lowering](../core/Vive/Surface/Body.lean) |
| A member of a mixed package | A shared interface or typed definition supplies the logical contract. The manifest selects its implementation. Core and Surface callers use the same member. | [Package source reader](../core/Vive/Surface/Package/Sources.lean) · [Core frame matching](../core/Vive/Surface/Package/Core.lean) |
| A logical `fn` or a physical `proc` | A logical signature names arguments, modes, results and returned origins. A physical signature spells out the places live on each exit. Lowering resolves calls against the actual frame. | [Typed CPU programs](spec/SPEC.md#typed-cpu-programs) · [logical signatures](../core/Vive/Surface/Frame/Logical.lean) · [physical frames](spec/SPEC.md#physical-frame-procedures) |
| A Surface body inside an existing Core `proc` | The Core header supplies the places. A value body `surface {` initializes a fresh word, and `surface -> place {` writes a retained word. Use `surface frame {` for explicit places and continuations. | [Value body adaptation](../core/Vive/Surface/Framed.lean) · [frame statements](../core/Vive/Surface/Frame/Statements.lean) · [worked frame](../core/tests/integration/source_forms/frame_places.vive) |

Run `./vive check FILE` on Surface or Core source, or `./vive check PROJECT` on a package. Both loaders pass declarations in memory with their source locations. Use `./vive surface check FILE` for a source report. Its `core_admission` field records whether Core checked the lowered module. If the checker refuses a captured frame, the Surface driver reports [`S_CORE_REJECTED` with phase `core-admission`](BUILDING.md#call-the-frontend-from-a-tool).

A logical header [builds its typed frame](../core/Vive/Surface/Frame/Logical/Schema.lean) directly. For example, `fn status n:word -> err:word = n` returns a word on success. The [physical header](../core/Vive/Source/Signature/Render.lean) says `ok = err:word err =` so the result name and the refusal delimiter are distinct.

Physical and logical procedures share [local declarations](spec/SPEC.md#update-places-and-branch-on-a-condition).
In a braced body, `a b:u8 := 0;` initializes two bytes, and `let a b:u8;`
declares them vacant. End a jump label's line at the colon before a fresh binding.

In a physical body, each expression in `return ok(…)` or `return err(…)`
uses its destination's type. In [the two-byte example](../core/tests/integration/source_forms/frame_places.vive),
`return ok(a = b, b = u8(n)?);` copies the old `b` into `a` only
after the conversion succeeds. If it refuses, both bytes are unchanged.
To swap two owners, write `return ok(first = move second, second = move first);`.
Each move consumes its source before either destination receives a value.

Use `emit-core` for a program with fixed inputs or `emit-core-export` for a callable procedure. The emitted file gives an anonymous result the name `result`, adding underscores until it differs from every parameter and local. Input slots retain their `read`, `edit` or `val` modes. Adjacent slots can share a type and mode, as in `read x y:word`. An inferred loan origin becomes explicit. For example, `fn borrow<T>(src:&T) -> &T = &src` declares `result?:ref<T>@src` in Core.

An emitted `codes` declaration keeps its source cells. Reading the file rounds floating literals at the declared precision, decodes byte strings and builds each numeric lookup table once.

A saved provider interface carries the same named type properties as a direct
Core query. For example, `slice.equal` on elements of type `T` can require
`integer`. Selecting that procedure with `[word]` discharges the property
through the Core integer check.

Lean clients can import [`Vive.Compiler.Check`](../core/Vive/Compiler/Check.lean) to check captured files with `fromFiles`, a single string with `fromSource`, or parsed modules with `check`. Import [`Vive.Compiler.Load`](../core/Vive/Compiler/Load.lean) to read a file and its imports with `load`. These entry points return a checked program on success. See the [build and export commands](BUILDING.md).

For a fixed-input file call, `run` and `build` share the [Core admission step](../core/Vive/Surface/Driver/Native.lean). If the generated program has no imports, Core checks the generated declarations directly. Otherwise, the file loader reads the imports with the generated root supplied in memory. Both paths check the executable entry before interpretation or C generation.

[Core entry admission](../core/Vive/Compiler/Entry.lean) treats an
executable `main` with protocol grants or without a single word result
as a service. With no inputs to bind, `build` uses its checked graph
and `emit-core` retains the executable frame.

For `build`, `--debug` retains separate value workers and selects Core's
stepping mode. `--debug-info` keeps the normal call and optimization choices.
Both use the resolved source paths in the native line tables. In a JSON
build request, set `"debug":true` or `"debugInfo":true`, respectively.

For a standalone value function, `run` can supply [byte and word views](BUILDING.md#pass-inputs-to-an-entry) to the checked callable. Reference borrows each input for the call and reports editable bytes on either exit. The [value converter](../core/Vive/Surface/Driver/Values.lean) packs record fields in declaration order and zeroes the inactive words of an outcome input. On success it decodes the active result using the same field offsets and tag ordinals.

For a call such as `first(data[lo..hi])`, the [value expression lowerer](../core/Vive/Surface/Lowering/Expressions.lean)
evaluates the endpoints in order. Both ordinary and provider calls
[check the window](../core/Vive/Surface/Lowering/Views.lean) before evaluating
the next argument. The checks establish `lo ≤ hi ≤ data.len` in the parent’s
units. To trace a scalar result, follow the [arithmetic operations](../core/Vive/Surface/Lowering/Arithmetic.lean)
and [numeric domain checks](../core/Vive/Surface/Lowering/Numeric.lean).

For an indented procedure, the [call evaluator](../core/Vive/Surface/Frame/Expressions/Calls.lean)
reads each input and captures window coordinates in order. It checks the
requested windows before granting the callee access. A failed check takes
the caller's failure continuation. A call test therefore receives the
callee's declared places on refusal, including any fresh diagnostic.

## Follow a call across both languages

The packet example calls from Core into Surface and back into Core. The interface tells Surface how to interpret the reader’s two exits. [Package manifest](../core/tests/integration/packages/mixed/vive.toml) · [interface](../core/tests/integration/packages/mixed/interface.vive)

```text
Core accept ── input bytes, index ──► Surface valid ── input bytes, index ──► Core read
            ◄── Bool as a word ─────              ◄── ok(value) or err() ──
```

The reader tries to read a little-endian 32-bit word at the byte offset `index`. Its declaration maps `ok(value)` to `Found(value)` and `err()` to `Short`. The Surface policy matches that sum. It returns `value != 0` for `Found` and `false` for `Short`. In both cases the outer Core caller receives an initialized Boolean on its success exit. [Core reader](../core/tests/integration/packages/mixed/reader.vive) · [Surface policy](../core/tests/integration/packages/mixed/policy.vive) · [Core caller](../core/tests/integration/packages/mixed/client.vive)

After building the tools, run the example from the repository root. At offset 0 the reader finds the word 1, so the policy accepts it. [Tool setup](README.md)

<!-- vive:run -->
```sh
./vive package run core/tests/integration/packages/mixed --entry packet.accept --inputs hex:01000000 0
```

```json
{"status":"ok","result":1}
```

At offset 1 only three bytes remain. The policy handles `Short` and successfully returns `false`.

<!-- vive:run -->
```sh
./vive package run core/tests/integration/packages/mixed --entry packet.accept --inputs hex:01000000 1
```

```json
{"status":"ok","result":0}
```

The paired implementation test also selects a Core policy for the same interface and checks both callers against the same cases. [Paired test](../core/tests/integration/packages/interop_policies.py) · [mixed package guide](../core/design/packages.md#mix-surface-and-core-procedures)

### Repair a provider prototype

Supply one `word` per Core type parameter, as in `= vector_push[word]`.
For an ordinary binding, the diagnostic for a wrong count points to the
selected target and shows the required spelling. Match each Core scalar
input name in the prototype and keep its Surface domain. Parameter order
can differ. A host schema error points to the parameter's `host` type,
including when one of its fields needs a missing record.
[Provider binding rules](spec/SPEC.md#s-library-002)

An owner can have a different Surface name when exactly one Core input
has the required type. If several inputs share that type, use the names
listed by the diagnostic. An edit or a view must retain the corresponding
Core input on both exits.

For a split `Ok`/`Err` result, list the fresh slots and taken inputs
live on each exit. Read the constructor fields in order. Each scalar
uses the next word and each owner uses the next owner in Core declaration
order. The same taken slot can therefore return on refusal. If an exit
has no field for a returned owner, add the field to the named constructor
or have Core consume the owner. The diagnostic uses the Core slot name
even when the Surface parameter has a different name. Compare a mismatched
carrier with the type the resource's finalizer consumes.
When a scalar is a singleton, it can stand alone or accompany one owner
without a word slot. A successful call with no resource input that
returns just one owner may also leave one unused status word.
[Proof of the slot mapping](../proofs/lean/ViveProofs/Surface/ProviderOutputs.lean)

An immediate `using` or `?` can follow the provider's two exits without
constructing an owning variant when neither exit needs to copy and release
a temporary word. See the [vector acquisitions](tests/records/field-scopes/source.vive)
and the [proof about temporary slots](../core/Vive/Surface/Ownership/Physical.lean).

A stored variant can declare its constructors in a different order.
Match their names and keep the payload fields in order. A misspelled
constructor shows the unexpected and missing names. A payload mismatch
shows the instantiated Core types and the types bound by Surface.
For example, a Surface domain backed by a word appears as `word`.
The stored variant is the only output. Every taken input must be vacant
on both exits, even if an arm carries that same resource.

If two providers return the same owning sum as a stored Core variant,
both must use the same variant. The diagnostic at the second prototype
shows both Core names.

The Surface request server and the language server both read file-backed
providers and resolve their imports when checking a standalone value module.
In the language server, open buffers take precedence over disk throughout
the provider's import tree. Each server can reuse its last checked declarations
when the roots, file contents and import targets agree. Both recheck the
client and its requested permissions.

In the request server, public queries share that result with source checks.
A source-only request can defer checking provider bodies until a caller
needs the public interface. An internal `--within` query runs separately.

A saved interface retains the published method bindings, requirements and
record layouts. Core checks the selected implementation in the linked program.

## Direct runtime scalar export

A standalone scalar export has three names. `--entry sum_to` selects the Surface function, `emit-core-export` names the Core procedure `surface_export` by default, and `nativeC export` accepts a C symbol such as `vive_sum_to`. A framed procedure keeps its authored name by default. Use `--export-name` to choose a different Core name. For both forms, `emit-core-export --map FILE` records the selected name in `core_entry`. A private operation or duty emitted by `emit-core-unit` records its private Core name in the same field. [Export commands](BUILDING.md) · [naming rule](spec/SPEC.md#s-export-001)

For an `f32` or `f64` procedure slot, the C status interface and
borrowing Rust binding carry unsigned 32-bit or 64-bit IEEE encodings.
`run` publishes the same bits for each floating result, even when
the procedure is named `main`. A [service main](../core/spec/SPEC.md#reference-execution-options)
starts without live inputs and reports physical rows.
[Floating calls](../core/design/ieee/README.md#call-a-floating-procedure)

With a Core provider, choose an export name outside its public procedures.
If the provider exports `surface_export`, pass another name with `--export-name`.
The default name and generated helpers cannot overlap public procedures imported
into the unit. A saved interface reserves each public name even if Surface
cannot read its signature. You can still select another procedure.

Frame aliases use Core name syntax, which allows a hyphen after the first
character. They must avoid all local procedures and public imports. A private
procedure in another file keeps its own meaning if you reuse its name.
For `--entry 'pass<K:key>' --export-name keep`, the forwarding declaration
and map name `keep<K:key>`. A caller can specialize it as `keep<word>`.
[Examples](tests/component/test_named_exports.py)

In a mixed source file, generated value helpers also avoid every local
`fn` and `proc` name, including declarations the value entry never calls.

Fixed-input execution generates `main`. If an imported provider already exports
`main`, rename that procedure or declare it `private` in the provider.

For the triangle example the default C pointer interface has this shape. [Source declaration](spec/examples/sum.vive)

```c
bool vive_sum_to(uint64_t n, uint64_t *result);
```

The caller supplies valid, aligned, writable result storage. The Surface domain of `n` is `0..20`, even though the argument travels in a 64-bit word. The C return value tells the caller whether the worker published a result.

| Surface outcome | C return | Caller’s result storage |
| --- | --- | --- |
| `sum_to(20)` | `true` | Receives 210 |
| Raw input 21, rejected by the entry guard | `false` | Keeps its previous contents |
| A successful function returning Bool `false` | `true` | Receives 0 |
| A scalar `Result[A,B]` returning `Ok(a)` or `Err(b)` | `true` | Two distinct pointers receive the tag (0 or 1) and the corresponding payload |
| A modeled trap in that `Result` function | `false` | Both words keep their previous contents |

The tag tells the caller which ordinary Surface value it received. The C status tells it whether it can read the outputs. The split-exit reader in the packet example uses an explicit constructor mapping at an internal call. For a `build-lib` bundle, consume its generated header, which describes its by-value result struct. For Rust bindings, the generated interface reflects which places are live on each exit. [Scalar result cases](tests/results/README.md) · [library bundle](tests/build/library/README.md) · [Core native interfaces](../core/tools/native.md)

## Changing a lowering

Choose a case where losing the source contract would change something the caller can observe.

| If the change touches… | Trace through the call | Useful starting point |
| --- | --- | --- |
| Domains or aggregates | Follow a source argument to its physical words. Check the declared domain, active variant tag and payload, and what reaches the caller when a guard fails. | [Value meaning](spec/SPEC.md#vc-001) · [outcome inputs](spec/SPEC.md#s-outcome-006) |
| Owners and finalizers | Record who owns each value before the call and on each exit. A source-level transfer can return the same physical slot on refusal. Follow that slot to the actual producer and the finalizer of its declared type. | [Custody](spec/SPEC.md#vc-004) · [composed resource calls](tests/modules/composition/entry.vive) |
| Returned loans | Follow the result back to the actual input or field that supplies its storage. Trace the point where the last loan ends and the owner becomes available for editing or cleanup. | [Loan rule](spec/SPEC.md#vc-005) · [resident lookup](tests/modules/composition/resident.vive) |
| Visibility, effects or host bindings | Surface reads the checked public declarations of the providers selected by bundled value modules. An explicit `--core-library FILE` replaces that selection and must supply all required bindings. The linked client then needs Core admission and its final host must supply the required capabilities. | [Provider selection](std/README.md#choose-a-module-and-provider) · [declaration query cases](tests/interfaces/README.md) · [host admission](spec/SPEC.md#vc-013) |
| Diagnostics | Trace the reported site back to the originating source operation. If a resource selects a missing Core finalizer, look at the target in the declaring module. | [Binding sites](../core/Vive/Surface/Provider/Carriers.lean) · [Diagnostic contract](spec/SPEC.md#vc-018) · [lowering](../core/Vive/Surface/Body.lean) |

For a signature or rule change, start with the paired specifications and identify the affected rule ID. Keep an independent expected result for each affected exit. Use the normal file or package loader to exercise the call, then inspect the generated worker if the change affects native behavior. `./dev check source` covers source forms, `./dev check packages` covers mixed packages, and `make test-surface-exports` follows scalar exports through Core Reference and a Rust caller. [Spec maintenance](../docs/spec/README.md) · [test selection and prerequisites](TESTING.md) · [independent package oracle](../core/tests/integration/packages/mixed_oracle.py)

## Proof and target boundaries

Core’s scheduler certificate covers the operations projected into its formal model. The translation from Surface to Core, native C rendering, the host compiler and external adapters each have their own evidence. For a target claim, identify the profile, checked revision, host and actual caller. [CPU support and trust boundaries](../docs/spec/CPU.md) · [Core specification](../core/spec/SPEC.md)

For a certified entry, the expanded Surface program and the Core graph selected by the compiler have the same finite serial Reference traces under the same policy and provider replies. The Lean guide shows how to certify a module and which expressions have an independent interpretation before expansion. [Lean specification and proof guide](../proofs/lean/README.md)

## Profile reviews and historical qualifications

Use the paired references for current rules and the qualification beside a fixture for its exact inputs, tool revisions and observations. The previous interface ledger contains the original reviews of host fields, provider declarations, ownership transitions, loans, task captures and collection operations. [Interface ledger at 6110b25923](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/CORE_INTERFACE.md) · [Surface research map](RESEARCH.md) · [resource coverage](RESOURCES.md)
