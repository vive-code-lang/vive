# Counted loops with read-only byte roots

An iteration limit does not prove that a byte window fits. A loop can
skip a read or break early. Each reached window checks its own extent,
including a window passed through several helpers. Mutating the original
limit or shadowing the index does not change the captured sequence.

Run `python3 -m unittest surface.tests.component.test_count_bytes` after
building the Surface compiler. The [typed window client](../typed/bytes.vive)
replays all seven manual histories. The [record filter](../../../authoring/bytes/record-filter/current.vive)
replays sixteen more using both `while` and `for`, including a skipped
faulting payload and a provider that returns an invalid byte.

## Draft qualification

[The independent packet](CONTRACT.md) and [literal cases](cases.json) freeze four
small programs/seven manual histories, ten refusal recipes, complete-authority
controls and a record-client edit before implementation. The original count
packet remains unchanged. Only its unused incoming-Bytes helper is deliberately
[adopted](adoption.json); imported Bytes/Words and other profiles retain their
refusals. Every unused function/type/local is still checked.

The implementation changes only count preflight. One incoming read-only root per
function and ordinary no-copy/no-store/no-return rules come from the existing
byte checker. Resources, Source imports, HostType/projections, Words and
mutable/multiple/stored/returned byte roots remain outside this intersection.
The owner-free route returns false for the resource-composition selector.

The 28 focused tests pass normally and with optimized Python; all 1,849 Surface
tests pass. Their interface fixtures are explicitly synthetic. The separate
real-tool run at `4b67137d0` now passes 345 commands, 28 Reference and 168 native
observations. All 39 binaries are retired, reclaiming 27,795,456 allocated bytes.
The separate normal context/edit gate now passes its bounded transaction at
`078fe6627`; source-cost gates remain pending. This is not a
new Core operation, runtime, ABI, static-refinement/native theorem or efficiency
result. Core compatibility is recorded in the paired change log.

[runtime.py](runtime.py) runs the frozen seven small histories plus the twenty
record histories through real providers, both requested Core emissions, complete
typed declarations, Reference execution and native O0/O2/fatal-sanitizer modes
at both guarded placements. Byte-identical products execute once. Its fully
coalesced run has 28 Reference and 168 native observations with 39 owned outputs.
A separately
calibrated raw leaf runs first. No malformed-host observations are included.

The [explicit Core review](core-review.json) binds the actual historical ab2/e4
tools to the current Core tree: only the two paired SPEC editions changed.
The receiver requires that review at a caller-selected immutable Git revision
and verifies the exact diff, blobs, build receipt and tool objects before targets.
It does not relabel those tools as a fresh build. See the receiver's `--help`
for its required producing revision, review revision and private output directory.

[evidence.py](evidence.py) inspects completed saved receipts without importing or
running the producer, compiler or targets. It passes normally and under optimized
Python. Four corrupted copies per mode reject a Boolean word, double-counted
route, false guard classification and changed C arity for their specific causes.
Both emissions are admitted and snapshotted, but their identical bytes count as
one executed treatment. The seven small histories, twenty reused/informed record
histories and raw-leaf calibration stay distinct. The [retained summary](results/summary.json)
records both immutable assets in the private
[evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05).
All 885 primary and fourteen verification members restore with exact bytes and
permissions; the downloaded reader passes in both Python modes. Saved consistency
is not execution authentication, a native theorem or a token-efficiency result.

```sh
python3 scripts/artifacts.py restore count-bytes --from release
```

The [normal context/edit gate](normal-tools/README.md) reuses U01→U02's
independent before96/after80 values, tests five precise
refusals per declaration engine and follows the actual edited path into native
execution. It passes 54 ordinary calls and the edited path's one Reference/six
native observations after a separately retained harness-placement failure.
