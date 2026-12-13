# Write bytes directly

Use a mutable byte view to store a word in one byte.

```vive
pub fn put(edit input:mutbytes, index value:word):word
  input[index] = value
  return input[index]
```

The store refuses if the index is outside the view or the value exceeds 255.
An earlier successful store remains visible after a refusal. A read into a
local captures the byte at that instant.

The index expression runs first. If it succeeds, Vive evaluates the value
expression before checking the destination. Effects of both expressions are
visible even when the store refuses. If the index expression itself refuses,
the value expression never runs.

The [typed examples](typed.vive) exercise checked numeric domains, windows
and partial writes. Run the [component test](../../component/test_byte_stores.py)
to replay the [original histories](CASES.json) in Reference and native C. The
native observer also checks surrounding bytes and the result on refusal.

```sh
python3 -m unittest surface.tests.component.test_byte_stores
```

## Original byte-store evidence

The following results and driver command describe the historical compiler.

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
