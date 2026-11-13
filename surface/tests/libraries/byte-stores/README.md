# Write bytes directly

Assign through an explicit mutable root without a provider wrapper:

```vive
module bytes;
pub domain Index=0..18446744073709551615;
pub domain Byte=0..255;
pub put(edit input:Bytes,index:Index,value:Byte)->Byte {
  input[index]=value;
  return Byte(input[index]);
}
```

Direct integer destinations such as `input[0]=255;` use fixed byte context.
Other expressions keep their independently determined numeric domains. A wider
typed value is permitted, but a value above 255 traps instead of truncating.
Readonly Bytes, Words, nominal lookalikes and host/raw carriers cannot write.
Existing whole-root, helper and half-open window authority remains unchanged.

The index is evaluated once and captured before the RHS. Both expressions and
their domain checks run before the store's dynamic bounds/width check. Therefore
an invalid destination can still observe completed RHS writes; an earlier index
expression trap skips the RHS. Failed stores write no destination byte and
never roll back earlier effects. Source traps leave result pointers untouched.
Use existing explicit provider Result operations when ordinary recoverable
refusal is the desired policy. Prior scalar reads remain snapshots.

The [contract](CONTRACT.md), [26 manual histories](CASES.json) and
[source](source.vive) were frozen at `dccf0f988` before implementation. Six new
Source methods plus 19 existing byte/word/group methods pass in normal and
optimized Python. Public API compatibility with a preexisting no-store body is
checked separately from behavior.

The corrected Linux run exits 0 with an inspected passing report: 147 commands,
52 Reference and 104 native observations across inline/shared and GCC O0/O3.
Normal check/API/body inspection and all 18 normal CLI emissions pass. Every
product receives real Core admission, Reference execution and independently
typed C consumers checking final bytes, canaries and trap-output sentinels.
Thirty-six owned executables were retired: 563,376 logical / 589,824 allocated
bytes. No Rust outputs; the shared active Core Lean cache remains retained.

The initial driver exits 1 after three CLI receipts and before Reference/native:
it requested `--context` without a provider. Only that request changed to normal
body inspection. Both attempts are preserved; compiler, Source and numerical
answers were unchanged. Producing provenance is `dccf0f988` plus captured local
compiler/test files, not a clean-commit run. Raw retention is pending; scratch
paths are recorded in `surface/PROGRESS.json`.

```sh
python3 surface/tests/libraries/byte-stores/runtime.py /tmp/vive-store-runtime \
  --head "$(git rev-parse HEAD)"
```

Use an unused output path and stable HEAD/compiler/tools during execution.
This bounded rule changes no Core source, operation, grammar, ABI or reviewed
lock. General mutable traversal, native refinement and performance/whole-agent
token gates remain separate.

[Retained Linux evidence](EVIDENCE.md) and [independent Darwin effects](DARWIN.md)
keep original and informed cohorts separate; neither needs a target rerun to inspect.
