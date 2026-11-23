# Native C observations for the checked deque drain family

Native C evidence for the six [histories](CASES.json) of the drain
qualification packet, produced at repository revision
`18710c152313512bc1124d1a80e95b47ff79180d` (HEAD, clean tree). The packet's
frozen `words` and `reference_expected` rows were not changed by this run;
this file only records what the real native exporter, a C compiler and a
physical allocator observer did with them. Uncommitted working-tree evidence.

## Pipeline and tools

The export path is the one the component and stdlib native checks use
(`surface/tests/stdlib/deque/check.py`, `surface/tests/native.py`):

1. Source check: `./surface/vive check application.vive --entry run
   --core-library core/std/deque_into_iter.vive --core-query compiled --lake
   <lean 4.19.0 lake>` → exit 0, `checked`, profile `scalar-0`, 40 functions.
   The provider is `core/std/deque_into_iter.vive` (it imports
   `core/std/owned_deque.vive` transitively) because the current
   `surface/std/deque.vive` facade carries both the drain and the into
   members; the client was copied next to a temporary `std/deque.vive`
   identical to the current production facade.
2. Emit: `./surface/vive emit-core-export ... --calls inline|shared --output
   program.vive` → exit 0 for both call modes.
3. Core admission: `core/.lake/build/bin/vive check program.vive` → exit 0,
   90 procedures, both call modes.
4. Reference: `lake env lean --run
   surface/tests/collections/vector/Reference.lean program.vive
   <inputs>/<deny> ...` → exit 0, twelve observations (six histories ×
   inline/shared); every row matched the frozen `reference_expected` object
   exactly (`status` returned, frozen `words`, `allocation_attempts` 1,
   `elements_held` 0, `fault` null).
5. Native export: `core/.lake/build/bin/nativeC export program.vive
   surface_export vive_vector` → exit 0; the emitted definition is
   `bool vive_vector(uint64_t x0..x4, uint64_t *result0..*result3)` (five
   inputs, four output pointers), both call modes.
6. Compile and run (details below), one process per profile per call mode,
   all six histories fed on one stdin tape.

Provenance: the run completed before any unrelated working-tree change
appeared — the only later edits to the tree
(`core/Vive/Surface/Ownership/{Check,Lower}.lean`, another agent's work) and
the Core tool rebuild that followed them postdate every command recorded
here, so every step above consumed tools built from clean HEAD.

Compilers and flags:

- clang: `clang version 23.1.4` (Target x86_64-pc-linux-gnu), `/usr/bin/clang`.
- Lean/Lake: Lake 5.0.0-6caaee8 (Lean version 4.19.0) from the pinned
  `core/lean-toolchain` toolchain; Core admission used the built
  `core/.lake/build/bin/vive`.
- Ordinary profiles: `clang -std=c11 -O0|-O2
  -Werror=incompatible-pointer-types -Werror=implicit-function-declaration
  -I core/runtime observer.c -o observe-O0|O2`.
- Sanitizer profile: `clang -std=c11 -O1 -g -fsanitize=address,undefined
  -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie
  -Werror=incompatible-pointer-types -Werror=implicit-function-declaration
  -I core/runtime observer.c -o observe-O1-asan-ubsan`, with
  `ASAN_OPTIONS=detect_leaks=1:abort_on_error=1` and
  `UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1`.
- Host observer: a five-input adaptation of the unchanged physical observer
  `surface/tests/stdlib/vector-views/observer.c`
  (sha256 `c759dc88a7098866207a40c90a973becd7b38436f73dcc3ec6991eecd637712c`),
  because this entry takes `run(mode,first,second,third,fourth)` and the
  original host reads four inputs. The adaptation keeps the same
  allocation/free callbacks and assertions and was held as uncommitted
  scratch (sha256
  `f068499a631669871040778808fabb1ff1404e96a584c822fe9042f5ecb31fd8`), so the
  frozen four-input observer contract above is untouched.

## Observations: history × call mode × opt level

All 36 native rows below show `status` "returned" and process exit 0. Words
are the tuple `(payload word 0, payload word 1, payload word 2, tag)`;
`attempts` is `allocation_attempts`, `bytes` the requested allocation sizes,
`live` the live blocks reported at history exit. Every history requested
exactly one 36-byte allocation (the four-slot ring: 4 slots × 9 bytes), or
had that attempt denied for `init-refused`.

| History | Mode | Opt | Exit | Words | Attempts | Bytes | Live |
| --- | --- | --- | --- | --- | --- | --- | --- |
| wrapped-middle | inline | O0 | 0 | 0, 2, 4, 1023 | 1 | 36 | 0 |
| wrapped-middle | inline | O2 | 0 | 0, 2, 4, 1023 | 1 | 36 | 0 |
| wrapped-middle | shared | O0 | 0 | 0, 2, 4, 1023 | 1 | 36 | 0 |
| wrapped-middle | shared | O2 | 0 | 0, 2, 4, 1023 | 1 | 36 | 0 |
| full-ring | inline | O0 | 0 | 0, 0, 4, 255 | 1 | 36 | 0 |
| full-ring | inline | O2 | 0 | 0, 0, 4, 255 | 1 | 36 | 0 |
| full-ring | shared | O0 | 0 | 0, 0, 4, 255 | 1 | 36 | 0 |
| full-ring | shared | O2 | 0 | 0, 0, 4, 255 | 1 | 36 | 0 |
| drain-refusals | inline | O0 | 0 | 0, 4, 4, 1023 | 1 | 36 | 0 |
| drain-refusals | inline | O2 | 0 | 0, 4, 4, 1023 | 1 | 36 | 0 |
| drain-refusals | shared | O0 | 0 | 0, 4, 4, 1023 | 1 | 36 | 0 |
| drain-refusals | shared | O2 | 0 | 0, 4, 4, 1023 | 1 | 36 | 0 |
| back-range-exhaustion | inline | O0 | 0 | 0, 2, 4, 511 | 1 | 36 | 0 |
| back-range-exhaustion | inline | O2 | 0 | 0, 2, 4, 511 | 1 | 36 | 0 |
| back-range-exhaustion | shared | O0 | 0 | 0, 2, 4, 511 | 1 | 36 | 0 |
| back-range-exhaustion | shared | O2 | 0 | 0, 2, 4, 511 | 1 | 36 | 0 |
| alternating-ends | inline | O0 | 0 | 0, 1, 4, 511 | 1 | 36 | 0 |
| alternating-ends | inline | O2 | 0 | 0, 1, 4, 511 | 1 | 36 | 0 |
| alternating-ends | shared | O0 | 0 | 0, 1, 4, 511 | 1 | 36 | 0 |
| alternating-ends | shared | O2 | 0 | 0, 1, 4, 511 | 1 | 36 | 0 |
| init-refused | inline | O0 | 0 | 1, 0, 0, 0 | 1 (denied) | 36 | 0 |
| init-refused | inline | O2 | 0 | 1, 0, 0, 0 | 1 (denied) | 36 | 0 |
| init-refused | shared | O0 | 0 | 1, 0, 0, 0 | 1 (denied) | 36 | 0 |
| init-refused | shared | O2 | 0 | 1, 0, 0, 0 | 1 (denied) | 36 | 0 |

Words were identical across inline/shared and O0/O2 in all 24 ordinary cells
and matched the frozen `words` in [CASES.json](CASES.json) exactly. The
`init-refused` history returned through the denied-allocation trap with the
tag word 1 and untouched payload words, `successful_allocations` 0 and
`free_calls` 0 (nothing to free); every other history freed its one
allocation (`free_calls` 1, attempt 0, 36 bytes, not from resize).

## Sanitizer runs

One ASan+UBSan run per call mode (six histories each), same tape, exit 0,
empty stderr in both modes: no address, undefined-behavior or leak
diagnostics under `detect_leaks=1` / `halt_on_error`. The observed rows were
word-for-word identical to the O0/O2 rows above (words, `allocation_attempts`
1, requested bytes 36, `free_calls`, successful/released/live counters).

## Comparison against the frozen Reference rows

The Reference interpreter rows (both call modes, twelve observations)
matched the frozen `reference_expected` objects exactly, and every native
row matched the same frozen `words` and `allocation_attempts`. No mismatch
was found in any of the 36 native cells or 12 Reference cells.

## Independent checks

- Exactly one initial allocation attempt per history: `allocation_attempts`
  1 in all 36 native cells and all 12 Reference cells, `requested_bytes`
  [36] (the ring `slots.init`); no other allocation, no growth, no resize.
- Zero live blocks at exit: the physical observer asserts
  `live_blocks == 0` before and after every history and
  `successful_allocations == released_blocks`; all runs passed, and the
  ASan leak detector was enabled on the sanitizer runs.
- Distinct outcome tags: the ordinary-exhaustion, early-cleanup,
  refusal-history and initial-refusal outcomes carry distinct frozen words —
  full-ring 255, back-range-exhaustion 511, alternating-ends 511 with payload
  (0,1) vs (0,2), wrapped-middle and drain-refusals 1023 with distinct
  payloads, init-refused tag word 1 with zeroed payload — so no two histories
  share a full word tuple, and the native cells reproduced each exactly.

## Limits

Scratch evidence, not a committed fixture: the five-input host observer and
the emitted programs/binaries live outside Git and nothing here is
committed. The histories are finite over one four-slot wrapped ring with
fixed inputs; they observe scalar Result words and physical
allocator/custody counters only. The C rendering, the C compiler, the OS
allocator and the observer remain trusted; no compiler, ABI, performance,
binary-size or database-parity claim follows. The drain-refusals history
exercises the two range guards, not the runtime-unreachable unexpected
arms, and no generic element type is covered.
