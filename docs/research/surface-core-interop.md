# Mixing Surface and Core in one package

**Implementation status.** The [package driver](../../core/design/packages.md#mix-surface-and-core-procedures) implements mixed source modules, shared declarations, split exits, native and Reference execution, and compiled dependencies. The design below records the original decisions. See the [M5 and Xeon qualification](../../benchmarks/results/2026-11-15-mixed-packages/README.md), [integration fixtures](../../core/tests/integration/packages/mixed_check.py) and [independent semantic cases](../../core/tests/integration/packages/mixed_oracle.py). Some Core types, including general returned loans, still require a Core body and caller or a Surface-expressible façade.

Use the existing Vive package driver to resolve both languages. Check a module’s shared declarations before its bodies, lower both languages into ordinary Core procedures, then give the whole call graph to Core admission and optimization. The design adds a way to describe a shared call. It needs no language runtime, foreign-function interface or second optimizer.

## A real starting point

Surface already calls the handwritten Core UTF-8 validator. The Surface library matches its success or refusal and returns a Boolean. In the other direction, Core can import an independently emitted Surface entry by name. Today the person building the program must connect those paths with `--core-library`, `--export-name` and an import of a generated file. The existing package driver understands checked Core libraries, their optional optimization information and their native objects. It has no first-class Surface source member. [Surface UTF-8](../../surface/std/utf8.vive) · [Core validator](../../core/std/utf8.vive) · [Named exports](../../surface/tests/named-exports/README.md) · [Core packages](../../core/design/packages.md)

I exercised both directions in one program at [`96305ab3f`](https://github.com/vive-code-lang/vive/commit/96305ab3f758ffce8732705736c37bb88048b379). An authored Core procedure passed its byte view to the named Surface export of `std.utf8.valid`, which called the authored Core validator. Core Reference and Clang `-O3` native execution agreed on all three inputs.

| Bytes in hex | Meaning | Caller observed |
| --- | --- | --- |
| Empty | Valid empty string | Success, value 1 |
| `41 c3 a9` | Valid ASCII and multibyte text | Success, value 1 |
| `c3 28` | Invalid continuation byte | Success, value 0 |

The last row matters. The validator refused with details, Surface returned `false`, and the outer Core call **succeeded**. I replaced only the middle procedure with handwritten Core, including the same `error <= 3` check on refusal. Both executors again returned the three expected answers. On an Apple M5 Max, Apple Clang 21.0.0 at `-O3` without LTO produced **byte-identical object files**, including all 1,212 instruction bytes, for the two programs. That establishes identical native code for this call chain. Paired runtime and separate-package measurements remain open. The [replay](#replay-the-existing-route) uses today’s tools.

## What an author writes

The following manifest and the `implements` and `exits` forms are proposed syntax. Register a file’s language once. Keep the `.vive` extension for both. Existing `[package].sources` entries continue to mean Core. New named modules can contain files from either language. The existing `[dependencies]`, features and host `[exports]` keep their jobs.

```toml
[package]
name = "packet"
version = "1"

[[module]]
name = "text"
interface = "text/api.vive"
surface = ["text/policy.vive"]
core = ["text/scan.vive", "text/client.vive"]
```

Use an interface file when a module wants a declaration independent of where its body lives. An ordinary public Surface definition or Core procedure can supply its own declaration when that suffices. Private helpers need no interface file. A declaration in the interface binds exactly one definition. Its author writes the public signature once.

```text
module text;
domain Word = 0..18446744073709551615;
sum Scan { Ok(Word), Err(Word,Word) }

scan(view src:Bytes) -> Scan
    exits ok(valid) = Ok(valid), err(valid,error) = Err(valid,error);
pub valid(view input:Bytes) -> Bool;
```

Here `scan` is shared inside `text`. Its two clauses name the live outputs on each Core exit. Both the successfully scanned length and the valid prefix on refusal occupy `valid`. Only the refusal path has an `error`. The Core body starts with `implements scan in src valid? error?` and uses the validator’s instructions. Formal order is the declared inputs, then outputs in order of first appearance across the success and refusal clauses. Reusing a name refers to the same slot and requires the same type. The full-word payloads let this example use the existing physical representation directly. A library that promises a narrower error domain must establish it.

```text
module text;
implements valid(input) {
    match scan(input) {
        Ok(_)    => { return true; }
        Err(_,_) => { return false; }
    }
}
```

```text
# text/client.vive — Core caller, with proposed qualified lookup
proc accepts in input:bytes answer?:word ok = answer err =
  call text.valid input answer ?
  return ok
end
```

The compiler binds `valid` to the same declaration from both sides. Core sees a retained read-only byte view, one fresh word on success with values 0 or 1, and no answer on refusal. Another module imports `text` and uses the same qualified name. A C or Rust consumer enters only through a separately selected host export.

To move `valid` to Core, replace its Surface definition with the body below in a registered Core file. The interface and both languages’ callers need no edits. The body inherits its formal types and exits. Core still checks the body, including the Boolean result.

```text
# Proposed Core definition of the same procedure
implements valid in input answer?
  locals valid_len?:word error?:word
  call scan input valid_len error -> yes no
yes:
  set answer 1
  return ok
no:
  set answer 0
  return ok
end
```

Moving `scan` in the other direction works under the same rule. A Surface body that implements its split exits must produce one of the two declared outcomes. If it can also trap on checked arithmetic, that third outcome does not fit this declaration. Diagnose the failing operation. The author can establish the arithmetic precondition or choose a returned tagged value with a separate failure exit when designing the API. Silently turning a trap into invalid UTF-8 would change the program.

## What a call means

A shared callable has **one logical declaration and one checked lowering to Core**. The logical declaration names the parameter and result types, nominal identities, value or place modes, effects and visibility. The lowering identifies ordered Core formals, representations, live slots on each exit, returned-loan origins and any checked-failure path. Ordinary declarations get their lowering from the type and mode rules. An explicit exit projection is useful for an existing Core API whose exit meanings cannot be inferred from two word slots.

| Source value or operation | Obligation at the call |
| --- | --- |
| Number domain or `Bool` | Use a Core word with the declared range. Admit a constant, a proved value or an explicit checked conversion. A raw word and a refined word have the same layout but different sets of legal values. |
| Value argument | Evaluate arguments once, left to right. Preserve the value even if another actual names the same binding or the raw Core callee can replace its input. Use SSA values or the existing `val` convention where possible. Allocate a distinct temporary only when observable mutation or address use requires it. |
| `view` / `edit` | Pass the existing typed place or descriptor. Preserve extent, element type, identity and read/write permission. Reborrow only for the declared lifetime. Do not allocate, copy bytes, or infer disjointness from dialect or parameter spelling. |
| Record or named sum | Carry its declaring type’s identity and agreed field or variant order. Use the existing admitted representation for that shape. Match can branch directly on exits. Materialize a tag and payload where the value lives across a join, is stored, or its ABI requires them. |
| Move, owner or returned loan | Account for which slots are live on entry, success and refusal, who must dispose of the owner, and which input place or field anchors a result. Both callers use Core’s checked place and cleanup rules. A declaration alone cannot teach Surface to express a new loan or destructor. |
| Effect, foreign operation or parallel call | Preserve declared Surface effects and Core requirements, including grants, permissible worker calls and the footprint of writes. Link reachability, inferred read-only effects and host authorization answer different questions. Keep the grant on its actual declaring origin. |

For example, a Surface task worker currently proves purity over its whole eligible Surface body and callees. An imported Core procedure with an empty optional memory-effect summary does not provide that proof. Keep that worker ineligible until the checker can establish the same property across the mixed closure. A private record transported inside a qualified worker also says nothing about its public task ABI. Public entries still use their selected result contract. [Imported effect bounds](../../surface/tests/effects/imported-bounds/STATUS.md) · [Qualified record workers](../../surface/tests/concurrency/record-workers/STATUS.md)

For the default value-returning contract, a returned `Result.Err(e)` is a successful return of a value. A checked failure follows the declared failure continuation without publishing a result. A split-exit declaration such as `scan` gives each ordinary Core exit a constructor. Verify that the mapping covers every constructor once and sources every payload from a live formal of the correct type on that edge. A Core fault still unwinds through its checked cleanup path. Effects that occurred before a refusal or fault remain observable. Code must never infer any of these meanings from the native status bit. [Surface call rules](../../surface/CORE_INTERFACE.md) · [Core exit and loan declarations](../../core/design/checked-declarations.md) · [Core instructions](../../core/Vive/Core/IR/Instruction.lean)

Check refinements at their point of introduction. For example, if a Core caller passes a raw word to a Surface `Byte` parameter, it must supply a checked conversion or an existing proof of `0..255`. A Core body implementing a `Byte` result has the same obligation. Reuse the existing guard when it dominates the call. An unsigned machine word, a same-width nominal type or an unchecked range annotation supplies no such proof. A plain Core signature with insufficient information can remain callable at its actual type. A small authored conversion is appropriate when the programmer genuinely changes the contract.

Use one compile-time elaborator for linked calls. Each frontend supplies the selected declaration, evaluated arguments and continuations. The elaborator derives Core actuals, required conversions and exit bindings by formal position. A Surface `match` on `scan` can connect its arms straight to the two Core successors. A Core caller of `valid` receives the one word directly. Once elaborated, the optimizer sees an ordinary Core call. This lets existing connector profiles migrate incrementally without a growing list of per-language adapters. [Current provider binding](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/core_calls.py)

## How the compiler builds it

```mermaid
flowchart TD
    M["vive.toml and dependency interfaces"] --> D["Resolve names and shared declarations"]
    D --> S["Check Surface bodies and lower to Core"]
    D --> C["Parse authored Core bodies"]
    S --> A["Core admission for both kinds of body"]
    C --> A
    A --> R["Reference execution"]
    A --> O["Existing checked SSA and optimizer"]
    O --> W["Worker placement and native C emission"]
    W --> H["Selected C or Rust host entries"]
```

1. **Resolve the package once.** Index public declarations by resolved package identity, logical module and member. Nominal types use the identity of their declaration. Today the package worker symbol incorporates `Proc.origin`. Give a mixed procedure a stable logical origin for symbol and nominal identity. Keep the physical file separately for diagnostics and foreign grants. Resolve qualified references before lowering to internal Core names. Diagnose missing or duplicate implementations with both declaration and definition locations. Keep file-private helpers lexical. Default `lib.vive` discovery applies only when the package declares neither sources nor modules.
2. **Check each body in its own language.** The Surface checker consumes the resolved declarations directly. It owns lexical names, type inference, range semantics and Surface effects. The Core checker owns frame occupancy, places, borrow origins and unwind. Lower a Surface procedure once per required instance, with its original source spans. An initial implementation can hand the existing loader generated Core text plus spans in memory. A parsed-module handoff can later remove that parse if measurements warrant it. Neither frontend constructs a trusted checked graph. [Surface module checking](https://github.com/vive-code-lang/vive/blob/651a370a1070077bd392e38ef1c72ea928600ea3/surface/compiler/modules.py) · [Core loader](../../core/Vive/Compiler/Load.lean)
3. **Admit the linked definitions.** Match each physical value, role and exit against the shared declaration. Use checked operations for every refinement that remains dynamic. A body may expose fewer effects than promised. It cannot add an undeclared duty, grant, failure meaning or write. Preserve both source origins in a mismatch diagnostic, for example “`text.scan` refusal leaves `error` vacant” at the Core return with a note at the interface clause. For source dependencies, use existing package admission and its memoized facts. For a trusted compiled dependency, consume its published interface. [Core package admission](../../core/Vive/Compiler/Package/Admission.lean)
4. **Give the existing optimizer an ordinary call.** Its inputs contain the actual procedure, slots, continuations and checked facts. Language of origin belongs in diagnostics and source maps. It is never an inlining cost, worker-placement constraint, alias promise or reason to erase bounds information. Local callers and callees see the same bodies as an all-Core package. Normal selected host roots receive normal host wrappers. [Checked program](../../core/Vive/Core/IR/Program.lean) · [Package worker ABI](../../core/Vive/Compiler/Package/ABI.lean)

The package dependency graph retains its cycle rules. Collecting declarations before bodies allows forward references and alternating Core → Surface → Core calls in one package. It does not establish termination or make a recursive Surface cycle legal. In the first implementation, diagnose a recursive component containing a Surface body if the Surface checker cannot admit it, and show the call cycle. A Core-only recursive helper can still implement an ordinary nonrecursive Surface-facing call.

### Separate compilation and edits

Extend the existing `.vpkg` interface with the logical declarations needed to type-check a Surface import and their association with the physical Core contracts. Use existing checked definitions for required generic instances, optional concrete bodies and optimization summaries, and existing target-specific objects. A bodyless dependency can serve either language when it contains an object for the target and configuration. If the object is unusable, rebuild from available source or report which artifact is missing. Keep source locations distinct from names and from the physical origin of a trusted foreign operation. [Package artifacts and cache](../../core/design/packages.md#what-a-library-publishes)

Record what each build consumed. A body-only port rechecks its implementation and recompiles its owning object. It also invalidates clients that actually consumed a changed body or summary. A change to nominal identity, domain, ownership mode, exit or effect rechecks clients of that declaration even if the native word layout happens to agree. A source-location edit refreshes diagnostics separately. Use the existing file-change detection, resolved dependency comparisons and atomic cache publication. There is no reason to hash every source on every build. `package interface` should show the logical and physical views of a single member, and inspection should take an author from a call through its checked SSA to either original source file.

## What zero overhead means

For the same semantics, implementation graph, visibility of bodies, target, flags and host root, changing the language of a call edge should add **zero runtime work**. No indirect dispatch, host-ABI round trip, second range check, extra descriptor copy, artificial out-of-line call or compulsory tag traffic. The strongest inexpensive check is to compare the admitted call and optimized code against a hand-authored Core control. Equivalent admitted code should receive the same worker placement and calling convention, including without ThinLTO.

Some differences have a cause that survives translating the whole program into Core. An actual raw-to-refined conversion may need a guard. An unavailable body may prevent inlining. A client storing a sum needs its representation. Measure each against all-Core with that same requirement. A mixed build that loses a proof, forces archival opacity, duplicates a body per export or introduces a wrapper where the matched Core build has none has an interop defect. Compile time, rebuild time and runtime are separate results. [Measured Core call boundaries](../../benchmarks/results/2026-11-06-core-packages/call-boundaries.md) · [Private helper placement](../../benchmarks/results/2026-11-06-core-packages/private-helpers.md)

## Delivery and qualification

| Step | Deliverable | Evidence before widening support |
| --- | --- | --- |
| 1. One mixed source package | Make `./vive package check` and `build` accept the manifest above. Lower once and admit both directions. Start with words, `Bool`, read-only bytes and the UTF-8 exit mapping. Keep existing export commands for inspecting generated code. | Run the three-layer UTF-8 program with both implementations of `valid`. Check independent expected results in Reference and native execution, original-file diagnostics, private-name rejection and the actual checked call edges. |
| 2. Match ordinary Core code generation | Use the shared optimizer and worker planner for all mixed calls, including multiple roots. | Compare a single-caller helper, a shared worker and a guarded byte accessor under all-Core, mixed and all-Surface where expressible. Inspect calls, allocations, copies, bounds checks and generated assembly. Run paired native trials on M5 and Xeon with identical body visibility and flags, starting without ThinLTO. |
| 3. Ship separate compilation | Publish and consume the logical interface through `.vpkg`. Exercise source, packaged bodies and object-only imports. | Measure clean build time and peak memory, no-op time, and rebuild after a private body edit, a body-language swap and a public-contract edit. Record which procedures and objects were rebuilt. Compare opaque with opaque and body-visible with body-visible. |
| 4. Expand the shared type surface | Add existing admitted record/outcome layouts, mutable views, then owners, loans and concrete generics as each frontend can check them. | Exercise a writable view with a failing continuation, repeated aliases, a taken owner on both exits, a returned loan with the wrong anchor, and an imported generic. Run the [one-head history application](../../surface/tests/algorithms/one-head-history/README.md) as an end-to-end client. |

Extend the [compiler export study](../../benchmarks/studies/core/compiler_exports/README.md) and its package controls for these comparisons. Use repeated short reads to expose per-call cost and larger buffers to distinguish that cost from the validator’s throughput. Report the paired timing spread alongside codegen differences. Compare `package check` time separately from C compilation and linking. The first releasable slice is step 1 plus the relevant step 2 comparisons. Surface authors can then use Core for missing operations without waiting for Surface to support every Core type.

## Replay the existing route

From the repository root with the pinned Core tools built, the following commands reproduce the mixed program. Set `LAKE` to the pinned Lake executable if it is outside the search path. Use the system Clang for the host probes.

```sh
tmp=$(mktemp -d)
export CC="${CC:-$(command -v clang)}"
./surface/vive emit-core-export surface/std/utf8.vive \
  --entry valid --export-name policy_valid --calls shared \
  --core-library core/std/utf8.vive --lake "${LAKE:-lake}" \
  --core-query compiled --output "$tmp/policy.vive"
cat > "$tmp/client.vive" <<'VIVE'
import policy.vive
proc accept in input:bytes out?:word ok = out err =
  call policy_valid input out ?
  return ok
end
VIVE
for input in hex: hex:41c3a9 hex:c328; do
  core/.lake/build/bin/vive opt probe "$tmp/client.vive" accept -- "$input"
done
```

For the all-Core control, keep the same client, function names, provider import and host entry. In the following commands both builds include the guard for the Surface library’s `Step = 0..3` domain. The design example uses a full-word error to illustrate a different public contract.

```sh
head -n 1 "$tmp/policy.vive" > "$tmp/control_policy.vive"
cat >> "$tmp/control_policy.vive" <<'VIVE'
proc policy_valid in input:bytes out?:word ok = out err =
  locals valid?:word error?:word
  call utf8_validate input valid error -> yes no
yes:
  set out 1
  return ok
no:
  le error 3 ?
  set out 0
  return ok
end
VIVE
sed 's/import policy.vive/import control_policy.vive/' "$tmp/client.vive" > "$tmp/control.vive"
for name in client control; do
  core/.lake/build/bin/vive opt probe "$tmp/$name.vive" accept \
    --save-c "$tmp/$name.c" -- hex:c328
  "$CC" -std=c11 -O3 -I core/runtime -c "$tmp/$name.c" -o "$tmp/$name.o"
done
cmp "$tmp/client.o" "$tmp/control.o"
```
