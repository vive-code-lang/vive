# Equally factored public writer controls

Status: **admission only**. Both handwritten Core roots check20 procedures at
`8d383b6ae`, actual exits0. The factored Source roots at `484919d19` emit and pass
Core checking in both call modes (eight command exits0). Reference/native
behavior, static-guarantee/edit parity and complete costs remain unqualified. This packet gives both languages one shared policy spine and
two scalar wrappers. Comparing two complete Source policies with one shared
Core policy, or the reverse, is not the proposed experiment.

## Frozen construction

The hand-authored [Core library](controls/core-library.vive) starts from the
corrected [prior control](../consuming-variants/core-corrected.vive), never from
Surface-generated Core/C. It keeps `writer_score`, corrected `writer_finish`,
input/refinement guards, explicit error ordering and owner-specific trap cleanup.
Its sole policy addition is a checked scalar `retry_pending` selector:

- [Retry wrapper](controls/core-retry.vive) passes literal `1`.
- [Discard wrapper](controls/core-discard.vive) passes literal `0`.
- Only `DirtyLeft` dispatch differs: retry the known suffix, or immediately
  consume it with `discard_dirty`. All other branches remain shared.

Each wrapper is a separate `run` root importing the **same** library file; this
is not a claim that two duplicate `run` declarations link into one module.
The common native provider remains
`surface/tests/resources/buffered-writer/uncertainty/provider.vive`. Its types,
operations, foreign functions and explicit host grant are identical on both
sides. Scripted studies may relocate only the library's provider import to the
independent model's checked provider; preserve every attempt and original file.

Give Surface precisely the same opportunity before comparing counts. Materialize
the existing public `writer_contract` unchanged. Move the existing client
helpers and policy into one module with a public scalar function:

```vive
pub policy(a:w.Byte,b:w.Byte,should_resolve:Bool,guard:Guard,retry_pending:Bool)->Score
```

Keep the retained retry body inside `if retry_pending { ... }` in the
`DirtyLeft` arm. After that returning branch, use the literal discard branch in
`public-owning-contracts/check.py::alternate_client`. Separate scalar wrappers
pass `true` and `false`, respectively. This uses existing scalar helpers and
imports; no owning-sum parameter, new spelling or inferred settlement is needed.
The [factored Source recipe](sources.py) now materializes that structure and
passes both emission/admission strategies. Its runtime matrix remains pending;
the earlier two full public clients are not the fair counted numerator.

## Independent expectations, frozen before execution

Use the existing manual cases and wire values, not either compiler's outputs.
The six rows in `uncertainty/{CASES,WIRE}.json` are frozen at `ad72cdb1a`;
the three separate cleanup controls are frozen at `58f0c8d1d`. Reusing those
stimuli is informed reuse. The two policies differ in exactly one of those six
contexts:

| History, in retained order | Retry score | Discard score |
| --- | ---: | ---: |
| Cleaned, consuming close Ok0 | 0 | 0 |
| DirtyLeft7 after byte17, terminal Ok0 | 290816 | 2650112 |
| NoReceipt0, no external progress | 524288 | 524288 |
| NoReceipt0, complete external progress | 524288 | 524288 |
| NoReceipt0, partial progress, release Err7 | 786880 | 786880 |
| NoReceipt0, authoritative complete resolution | 1048576 | 1048576 |

For retry, preserve every retained event, sink, request, custody and terminal
count. For discard, the independent literal expectation is the existing
[`ALTERNATE`/`ALTERNATE_WIRE`](../../tests/modules/public-owning-contracts/check.py):
input `[17,33,0,0]`, score **2650112**, sink `[17]`, requests `[[17]]`, results
`[1]`, discarded suffix `[33]`, no retry, one flush and one physical close.
Its complete events are `open:W17`, `queue:W17:17,33`,
`write-prefix:W17:17`, `pending:W17:7`, `discard:W17:33:ok`.
Custody is `Clean → Dirty → Dirty → Dirty → Dead`, with no live owner or queue.
This is a distinct client-policy history over a reused stimulus and actor.

Keep these discriminating controls separate from the original six:

| Control | Literal requirement for both policies unless stated |
| --- | --- |
| Pre-call `Guard1` narrowing | False; raw sentinel `987654321` unchanged; Dirty discarded once before any flush |
| Consumed Core refusal | False; same sentinel; provider settles Dirty once; no caller second terminal |
| Selected `NoReceipt(Uncertain,64)` | False; same sentinel; release selected Uncertain, never old Dirty |
| Cleaned followed by close Err7 | **2125824**, not original defective Core's 2097600; consuming close once |
| DirtyLeft7 followed by immediate discard Err7 | Discard policy **2912704** (`11×262144 + 7×4096 + 7×64`); no retry or second terminal |
| Invalid `a=256`, `b=256`, Bool2 or Guard2, one at a time | False before acquisition; sentinel unchanged; no file/events; test every invalid input even if a branch ignores it |

The new discard-error control is scripted until a separately frozen native
adapter stimulus exists: the retained native actor's discard always succeeds.
The public packet's CloseErr7 native run is also scripted score-only. Do not
relabel either as file/event telemetry. Preserve original6, cleanup3, CloseErr7,
alternate-policy1 and new discard-error1 cohort identities.

## Qualification routes

Run only at a committed source pin with fixed prebuilt tools; do not rebuild
them as part of qualification. The receiver is the next implementation step.
Freeze command argv, actual/expected exits, source/provider/tool identities and
every failed attempt. From the repository root, for each Core root:

```sh
core/.lake/build/bin/vive check "$CORE_INPUT"
(cd core && "$LAKE" env lean --run "$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean" "$CORE_INPUT" "$TAPE")
core/.lake/build/bin/nativeC export "$CORE_INPUT" run vive_writer_run --trust-foreign-module "$PROVIDER" > "$C_OUTPUT"
"$CC" -std=c11 -D_POSIX_C_SOURCE=200809L -O2 -I "$VIVE_ROOT/core/runtime" -I "$ACTOR_DIR" -include "$ACTOR_DIR/writer_actor.h" "$C_OUTPUT" "$ACTOR_DIR/writer_actor.c" "$ACTOR_DIR/host.c" -o "$BINARY"
"$BINARY" 1 17 33 0 0
```

`LAKE`, `CC`, study paths and provider grants must be explicit absolute paths;
run the Lean reader from `core/` so its project imports resolve. `TAPE` selects
procedure `run` for direct Core and `surface_export` for Surface emission.
The fixed Core roots are `controls/core-{retry,discard}.vive`. Repeat native
with `-O0` as well as `-O2`; execute the complete table, not only the example
scenario1 command. Use independent `compare_native` for retained histories and
the literal alternate oracle for discard. Assert `elements_held == 0` in the
Reference receiver. Missing native grants must separately refuse with exit1;
six retained same-score replay faults must still fail the effect observer.
Retire only the receiver's own executables after their final consumer.

For the factored Surface roots, freeze ordinary `surface/vive check`, `api`,
`emit-core-export --calls inline|shared`, resulting Core checks and the same
Reference/native routes. Test both literal wrappers and require their four-input
guards, exact scores and selected-owner cleanup. Retain any Source emission
budget refusal; do not increase budgets or discard a failing strategy.

## Residual parity and accounting gates

Manual Core guards do not reproduce Surface's static numeric refinements,
opaque Source identities, public type closure or finalizer-origin binding.
Core's linear resources still provide their existing checked custody guarantees;
do not describe Core as untyped or charge it invented boilerplate. Imported
Source factory authority, arbitrary resource-family composition and all15
numeric policy paths remain separate obligations beyond this finite matrix.

Surface's provider-bound edit token covers private helper bodies and provider
texts. Before use, require a changed shared helper/provider with identical API
to invalidate the captured complete input identity on **both** sides. Core can
use existing exact-file/checked-snapshot manifest guards; no equivalent ordinary
Core one-body edit/apply tool has been qualified. Keep that real tooling gap
explicit; a hand-written hash check is not Surface's `E_STALE` transaction.

Count the complete unique shared policy, contract, wrappers, imports, comments
and formatting once for the two-client package. Also show each client's cold
transitive cost and repeated uncached total. Charge the common actual provider,
actor and observer equally; never charge shared provider code only to Core.
Use both pinned cached tokenizers and the strongest **qualified** factoring,
including peer improvements. Count no generated lowering as an authored control.
The historical original Core bug/losses and current unrun candidates stay visible.
Source-only text counts, native size and complete retrieval/edit/repair/teaching
costs are distinct results; no minimum2x or whole-agent claim follows here.
