# Read bytes directly

The return domain can check a selected byte or the byte count.

```vive
module bytes;
pub domain Index=0..18446744073709551615;
pub domain Byte=0..255;
pub read(view input:Bytes,index:Index)->Byte {return input[index];}
pub length(view input:Bytes)->Index {return input.len;}
```

In the normal profile, both `view` and `edit` built-in Bytes roots support
these reads. Only the selected byte or count receives the domain check.
The index needs its own numeric domain or an unsigned word literal.
`Byte(input[index])` and `Index(input.len)` spell out the checks when the
destination leaves the domain open. The original F01 and F02 cases now succeed
because each return declares a numeric domain. The remaining
refusals and the permissions of internal profiles are unchanged.
[Checked reads](../../../spec/SPEC.md#s-library-018)

A read of an edit root is a scalar snapshot. Later writes do not change it;
later reads see current bytes. Readonly roots cannot fill edit formals. Existing
helper windows and readonly reborrows retain their authority and cleanup. Ordinary
provider refusal is distinct from a Source trap: a refused store does not write,
write-then-Err0 keeps its write, and a later read guard/trap does not roll back it.
Named Change Refused0/Changed1 has four output words; builtin Result Ok0/Err1 has
two. The qualification preserves both independent contracts.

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
