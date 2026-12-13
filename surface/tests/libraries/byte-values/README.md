# Read bytes directly

Read an octet or the length of the current view. Use a domain conversion
to restrict the result.

```vive
pub domain Nibble = 0..=15
pub fn read(input:bytes, index:word):Nibble => Nibble(input[index])?
pub fn length(input:bytes):word => input.len
```

The read refuses if the position is outside the view or the byte exceeds 15.
A local that holds a byte read before a write keeps its previous value. A
second read observes the bytes after the write.

See the [shared](typed.vive) and [mutable](typed_mutable.vive) clients for
nested windows, checked lengths, and snapshots around a provider call. In
the mutable client a successful call may return a stored `Refused` value.
Check the payload to distinguish a refused store from a completed write
followed by a provider error. A later failed domain conversion preserves the
completed write even when the caller receives no result.

The [component test](../../component/test_byte_values.py) replays the
original byte histories and checks parameter and result domains.

```sh
python3 -m unittest surface.tests.component.test_byte_values
```

## Original byte-value evidence

The following results and commands describe the historical compiler.

The [contract](CONTRACT.md), [32 manual histories](CASES.json),
[19 manual APIs](APIS.json), [12 refusals](REFUSALS.json) and Source/provider were
frozen at `3aad5a6be` before compiler changes. The first actual runtime passes
64 Reference / 128 native observations across inline/shared and GCC O0/O3.
Actual declarations query, generated Core admission, maps/C, independently typed
C headers, final bytes, canaries and trap-output sentinels are retained. Runtime
holds `c732c221c` plus captured compiler/test files, without a clean-commit claim.
All 76 owned ELF outputs were retired: 1,197,776 logical / 1,253,376 allocated
bytes. No Rust outputs were created; shared active Core Lean tools/cache remain.

Shared view projection machinery preserves all 12 old Words APIs and 24 exact
inline/shared Core texts captured before code. That is compatibility evidence,
not a new numerical/Core baseline. Focused byte/Words checks pass 13 methods in
normal/-O Python, 117 adjacent methods and 81 units normally. The first test run
had four harness failures: raw controls rejected at older parser/type stages and
the test guessed a Words-style frame symbol; importing an existing TestCase also
collected nine prior methods. Corrected test-only changes preserve the original
receipts; no compiler, frozen API or numerical answer was repaired.

```sh
python3 -m unittest surface.tests.component.test_byte_values -v
python3 surface/tests/libraries/byte-values/runtime.py /tmp/vive-byte-values \
  --head "$(git rev-parse HEAD)"
```

[Normal CLI/context/edit](tools/README.md) now passes 30 CLI /56 total commands,
with 20 successful declaration-host requests and unchanged binary. One exact
edited read passes Reference/native O3 separately from two informed index-effect
cases (four Reference/four native O3 across both routes). The first producer
receipt failure remains separate; no original32 runtime rerun. Immutable evidence
retention follows.
Paired D146/C157 records S-LIBRARY-019; existing bytes.load/bytes.len, carriers,
host ABI, Core source and reviewed lock are unchanged. Captured prebuilt Core
tools keep their actual identities; newer JSON-source changes do not relabel the
numeric tapes as a fresh tool build. No rollback, general native/lifetime/Fault
theorem, performance/application parity or minimum whole-agent2x result follows.

[Retained Linux evidence and restore instructions](EVIDENCE.md) preserve the
original and corrected receipts alongside the independent Darwin qualification.
