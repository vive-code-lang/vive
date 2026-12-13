# Read through a mutable byte view

A helper can borrow a whole mutable view or a half-open window to read it.
The caller recovers edit access when the helper returns.

```vive
fn sample(data:bytes):word => data[0]

pub fn replace(edit input:mutbytes, first last value:word):word
  before := sample(input[first..last])?
  input[first] = value
  return before
```

The helper sees the original backing storage. The scalar `before` keeps the
value read before the write. If the window is invalid or empty, this example
refuses before it writes.

The [typed clients](../mutable-bytes/reborrows.vive) also exercise nested
windows, endpoint effects and recovery after an ordinary provider error.
The [component test](../../component/test_byte_reborrows.py) compares the
original results and bytes in Reference and native C. It checks that a
claimed read-only interface cannot grant write access to a provider.

```sh
python3 -m unittest surface.tests.component.test_byte_reborrows
```

## Original reborrow evidence

The following results and commands describe the historical compiler.

| Gate | Evidence at frozen inputs `e4c285e7e` |
| --- | --- |
| Handwritten Core controls | 12 Reference / 24 native behavior observations |
| Both Surface routes | 24 Reference / 48 native behavior observations |
| Separate null-backed empty extent | 2 Core + 4 Surface native observations |
| Handwritten admission controls | Real readonly provider accepted; both writable providers refused |
| Fresh writable provider facts | Two Source binding refusals |
| Forged readonly facts | Two actors × two routes Source-admitted, actual Core-refused; never executed |

The [policy](POLICY.md), [manual answers/APIs](CASES.json) and independent Core
controls were frozen before Source implementation. The implementing agent did
not inspect numerical answers or the Core controls. The twelve normal histories
cover write/read/write, offset and nested loans, parent restoration after Ok/Err,
exact Err11, ordered endpoint stores, later traps and named nullary outcomes.
Builtin Result uses Ok0/Err1; named First uses declaration-order Err0/Ok1.

The exact old S14 and count R04 mixed-declaration refusals are intentionally adopted;
[ADOPTION.json](ADOPTION.json) preserves its original source. The previous S03
window adoption remains separate. An additional historical writable-access
refusal was already admitted by whole-root mutable support before this patch;
the baseline comparison and explicit receiver correction remain separate. Readonly-to-edit, stored/escaping descriptors,
multiple roots, imports and resource/host/Words mixtures remain refused. Readonly
provider Result prototypes are not newly admitted; helpers translate named
outcomes explicitly.

Runtime receipts are initially at `/tmp/vive-byte-reborrows-1113`. The producing
revision is `e4c285e7e` plus the retained two-file compiler patch and candidate;
this is not clean-commit provenance. Captured Core executable identities are
retained before/after; Reference uses the existing Lean cache. No new Core build,
ABI, source-lock refresh or native optimizer qualification occurred. All 42
owned native binaries were retired after their consumers: 686,728 summed logical
bytes. Shared active Core caches remain; no Rust outputs were produced.

The first admission-reader assertion incorrectly looked for the word “type” in
Core's refusal. The actual diagnostic was already `expected mutbytes, found bytes`.
That failed report is preserved separately; the corrected reader checks the
specific diagnostic. No language, provider, manual answer or Core control changed.
Seven new plus nine parent Source methods pass normal/-O; 56 adjacent methods
and 81 unit methods pass normally. Public CLI/edit histories and [durable retention](EVIDENCE.md) now pass their
separate gates. Four histories / 13 CLI calls at `5b393e593` add no post-edit
runtime; 470 release members restore with exact bytes/modes and saved inspection.
Complete agent-cost gates remain open. These finite observations establish no general lifetime/async/native
proof, performance, deployment-size or minimum whole-agent 2× result.

The broader adjacent regression run first exposed those two historical refusal
expectations. They are retained unchanged in their original packets; receivers
now use exact-source adoption records, rather than skipping unrelated refusals.
The two new readonly-to-edit diagnostic forecasts expected S_TYPE; the existing
capability check correctly reports S_VIEW. The diagnostic ledger preserves both
forecasts and the reviewed result.
