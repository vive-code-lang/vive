# Private scalar return inference

An ordinary private helper can omit its scalar result contract when exact
signature discovery determines it before body checking. Public contracts stay
explicit. This packet changes no Core ABI or ownership permission.

## Recorded state

Implementation/tools acf336315 builds all five tools with exit 0 (130.090 seconds). All 54 inference-focused methods pass at 5cf2ecc69 (7.190 unittest seconds); 15 resource/record methods pass at dfdfc4f65 (13.647 seconds). Runtime at dfdfc4f65 / tools acf336315 passes all 270 commands, 48 Reference / 96 native observations over the same six manual main contexts, plus four package runs qualifying the route and original/edit/restore on one cache (two distinct states). Exact private types, selected APIs, checked Core, raw trap sentinel and canaries agree. All 48 native outputs and owned package cache are retired. Original diagnostic/setup/receiver failures are preserved with additive explanations; frozen controls/values remain unchanged. Previous 2,981-test full retains earlier pins; new full/archive deferred to stable batch. No compiler-speed, binary-size or whole-agent token gain is claimed.

The frozen [packet](DESIGN.md), [manual values](CASES.json),
[selected API](API-SELECTION.json) and [fences](FENCES.json) predate implementation.
The six main inputs expect 3, 7, 7, a checked range trap, 2 and 9. Reversing source
and branch/call order reuses these histories. The [cache edit](CACHE.json) changes
private N/3 to equal-range Other/7 and restores N/3 while the public API stays
identical. The restored step reuses the original expectation; it is not a new
independent history. The existing two-input scalar host observes published words,
trap sentinel and canaries; it does not add a provider or native ABI.

The original packet's bare Result omission was corrected before freeze to
S_INFERENCE because no whole outcome identity is established. Preserve this
boundary and the original local literal-only match refusal. Neither a bare tag
nor a conversion output supplies a private nominal default. Prior full-suite or
native results retain their earlier revisions; they do not qualify this feature.

## Preserved failures and storage

The first 54-method run found an ungrounded recursive input. The frozen actor
and forecast remain; [ADOPTION.json](ADOPTION.json) distinguishes its correct
S_INFERENCE from the additionally typed actor's S_UNSUPPORTED cycle refusal.
The first adoption test replaced a call as well as the declaration; its count=1
repair changes no compiler rule. The first runtime receiver compared package
status/result JSON to HostReference bool/words JSON. The receiver now follows
Package.Command / Opt.ProbeABI's existing wire format and keeps all frozen values.
Both failures retain original receipts. A pre-build direct Lean probe used old
imported signatures; the subsequent dependency-aware build is the passing result.

Selected receipts persist under `.research-cache/evidence/` in
`private-scalar-returns-linux-20261118-local`. No fresh full or release archive
was run for this extension; batch those at the next stable compiler checkpoint.

## Combined regression correction

The first accumulated full at `a2be31754` / tools9cc stops with exit1 after
1,816 tests: an owner helper with no result contract refuses S_SIGNATURE instead
of the preserved S_UNSUPPORTED. It is a diagnostic regression, not an admitted
owner program. Parser correction `81baeb917` excludes non-value access modes
before result inference and adds direct view/edit/take regression cases. All
five tools rebuild with exit0 (76.996 seconds); all35 focused original owner,
private inference, package and template-syntax methods pass (8.136 seconds).
The original full log, ledger and suite summary remain. A corrected complete
run is queued; it will also record subtest failures explicitly. No fresh full
pass is claimed. Keep the previous native cohorts at their original tool pins.

## Completed combined checkpoint

Corrected full at `d3454abe8173ffbdedfb1c515220a6128e858a29` / tools
`81baeb9179b27bad09e6b788fbd44e7c522b8bc1` passes all2,995 tests with zero
failures/errors/skips and actual suite/supervisor exit0. The8,985 durable events
are exactly start/success/stop for2,995 unique IDs. Timings:637.084 unittest,
638.816 suite and641.045 supervised seconds. No Cargo target was created.
The first1816-test failed run remains separate. Selected receipts persist under
`surface-batch-full-linux-20261118-local`; release retention is pending. This
completes the accumulated regression, not an end-to-end proof or performance gate.

Continue implementation: compact checked package callable queries (#473) and a
separate shared document-index refactor. Their scratch proposals are ready; no
post-change build or new feature result is claimed yet.
