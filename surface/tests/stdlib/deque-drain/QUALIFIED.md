# Checked deque drain family

Six independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive). The client is mode-dispatched and each mode
takes one owned four-slot deque: mode 0 drains the logical middle [1,3) of a
wrapped ring (occupied slots 1,2,3,0), watching drain_len fall 2→1→0 and the
displaced values third+13 and third+23 leave through the front cursor before
finish_empty moves the surviving prefix and returns the deque;
mode 1 drains the full ring [0,4) with all four residents leaving in logical
order (the wrapped slot 0 last) and finish_empty repacking an empty ring of
capacity four; mode 2 refuses drain(2,1) on the first>stop guard and
drain(0,5) on the stop>length guard, rechecking length, capacity and residents
on the identical Err deque after each refusal; mode 3 drains the logical back
[2,4) with the second displacement read through the physical wrap, then takes
Empty from both drain_next and drain_next_back past exhaustion before
finish_empty; mode 4 drains [1,4) alternating the two cursors, so the reads
run third+13, fourth+24 (back cursor through the wrap), third+23, then Empty,
and finish_empty returns the one surviving resident; the final history refuses
the initial allocation. The tuple payload is (final length, final capacity,
mode-local evidence mask). Because the drain members take the deque and hand
back a Drain resource, every history settles its owner in every path: the Err
payloads rebind the returned deque or drain, and each unexpected branch binds
the release before the ordinary return.

| Check | Actual exit and scope |
| --- | --- |
| Provider snapshot | `declarations --snapshot core/std/owned_deque.vive` exit 0; the pinned drain edges (`deque_drain` first≤stop≤len guards, `deque_drain_len` back−front, `deque_drain_next`/`next_back` front/back cursors through the wrap, `deque_drain_finish_empty` shorter-side move, `deque_drain_discard` destructive finalizer) were read from `core/std/owned_deque.vive` before the client was authored |
| Source check | 0, profile scalar-0, 34 functions, against the current `surface/std/deque.vive` copied to a temporary `std/deque.vive` |
| API | 0, fingerprint `b36b9a9071494da823a39dcfadc54cfe56eced351f8e53ebb2cf76dd7dfccdc8`, entry `run(mode,first,second,third,fourth)->Report` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 83 procedures) |
| Reference | 0 for both call modes, twelve observations (six histories × inline/shared); every tuple, `allocation_attempts` 1, `elements_held` 0 and `fault` null matched the hand-frozen rows |

The frozen fixture was authored and validated against `52b2784c4` with the
drain family landed at `6efd7d1e1` and the facade API set updated at
`3568328b3`; the test files are uncommitted working-tree additions. The
expectations were frozen by hand from the Core drain internals and matched the
Reference interpreter row for row on the first run. The two authoring
corrections recorded here are binder-driven, not semantic: the first draft
returned `Unexpected` while the taken deque was still live, which the checker
rejects (`S_RESOURCE`: an ordinary return must consume the live owner), and a
`match` is not accepted inside an `if` block, so settlement uses the
`settled:=deque.release(...)` binding form. The same settlement shape settles
`drain_finish_empty`'s Err drain and the unexpected-success drain arms through
`release_drain`.

Limits: these are finite histories over one four-slot wrapped ring shape with
values fixed at inputs 1,2,3,4; they observe only the scalar Result words and
the Reference allocator/custody counters, cover no native execution, no
allocation-denied drain growth (drain allocates nothing beyond the initial
`init`), no `drain_finish_empty` refusal path beyond the unreachable Unexpected
arms, no prefix-move finish branch with its head shift (mode 0 executes the
one-resident suffix move and modes 1, 3 and 4 the zero-count no-move branch),
and no generic element type.
They do not broaden provider authority or establish database parity.

## Maintained native replay (2026-11-23)

[check.py](check.py) retains a runnable check for the six original histories
and adds the independently specified [partial-drain case](EARLY-RELEASE.json).
The latter drains `[1,3)`, yields `22`, checks that `drain_finish_empty` refuses
with one unread resident, then releases the returned drain. The outcome words
are `[0,22,1,1]` (success tag, yielded value, unread length, release success).
The native observer checks one 36-byte allocation request per row, one free
of that same block after each successful initialization, no free on refused
initialization, and zero live blocks at exit. The Reference observer checks
exact outcomes, allocation attempts, held elements and fault state.

From the repository root, use the pinned Lean toolchain and a fresh output
path in registered task scratch.

```sh
(cd core && lake build surfaceCompiler declarations vive nativeC)
python3 surface/tests/stdlib/deque-drain/check.py \
  --output /tmp/vive-deque-drain-replay --cc clang-18
```

Validation used compiler/provider revisions `ee243a230` and `90110e920`, Lean
4.19.0 (Lake 5.0.0-6caaee8), Clang 18.1.8 and the replay sources in this packet.
On each revision the build and replay exited 0, all 37 recorded replay
subprocesses exited 0, and all 14 Reference and 28 native observations matched.
Native observations cover both inline/shared and O0/O2. The
[earlier sanitizer run](NATIVE.md) covers the six original histories. These are
finite word-deque histories.
