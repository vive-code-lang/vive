# Vive recovery checkpoint

Continue autonomously on shared main. No owner pause is active. Root
Shahzad/Codex owns tracked writes, HEAD/index, builds, qualification and publication;
helpers use scratch only. Read `.local/LOCAL_AGENTS.md` for the private recovery
pointer. Credentials and private history remain outside this publishable tree.

## Current delivered tool and compiler work

S-TOOL-002 adds `./vive package signature ROOT [--entry MODULE.MEMBER]` for source
package directories and root `.vpkg` artifacts. It uses normal admission, decodes
every logical module/required definition before selection, verifies canonical map
origins and projects only root-package public logical Surface contracts. It
returns compact checked names, binders, modes, results, import/expression hints
and nonempty effect requirements, while required definitions remain in artifacts.
Private finalizers stay hidden even under a malformed public flag. Unknown names
refuse S_SIGNATURE; known physical/Core-only entries refuse S_UNSUPPORTED and use
their separate Source query. There is no native generic entry or cache bypass.

Source signature reports also expose existing checked effect requirements:
public declared bounds and private transitive requirements. Even an unused
`spawn` bound remains a caller obligation. Empty compact keys are omitted;
canonical API omitted/explicit-empty annotation semantics remain unchanged.
Read the [qualification](surface/tests/queries/package-signatures/QUALIFIED.md).

The separate document refactor shares the existing Authoring.Document index
through neutral Surface/Document.lean. Package definition extraction indexes once
per source unit and preserves raw Unicode bytes, bounds and the authoring API.
Fifteen manual character/line/EOF/ordinal cases and actual package/editor tests
pass. A prototype Option guard was corrected in scratch before tracked adoption;
both scratch receipts remain. This is no measured compile-speed claim.

## Actual checks and integration

Initial implementation `b6bcbfb83` builds all five tools with exit0 (42.988s),
then12 focused methods pass (11.782 unittest seconds). Final implementation/tools
`aadaf9e6d4f8410e25819620eeef698eca723b0e` builds all five with exit0 (11.139s);
46 focused query/effects/Unicode/editor/package methods pass (12.457s).
At `316526cc7` / those tools, all5 strengthened query methods pass (4.737s):
exact pure/effects reports, private/malformed/physical-scope refusals, source and
source-absent root-artifact parity, same-cache changed effect header, invalid
required artifact body refusing selected ordinary lookup and exact restoration.
Original pure fixtures were not regenerated. Old CLI and missing-effects
baselines retain their distinct expected-status pins.

Merge `77c013eb3` preserves Jeff's FFmpeg work through `518bea048`. Its81 paths
change no compiler/runtime/package infrastructure. A three-command Source,
pack and source-absent artifact query smoke passes with unchanged aada tools;
no compiler rebuild or application-baseline repeat was needed. Peer FATE/J2K/
Vulkan results remain peer evidence. Paired D293/C305 static checks pass with
965 reviewed source paths and28 examples; no reader styling changed.
Selected receipts persist under `.research-cache/evidence/` in
`package-signatures-linux-20261118-local`. No own native executable or Cargo
outputs were added by the query gate; temporary caches are retired. Retain the
active2.7GiB Lean cache.

## Latest accumulated full

The complete full at `d3454abe8173ffbdedfb1c515220a6128e858a29` / tools
`81baeb9179b27bad09e6b788fbd44e7c522b8bc1` passes all2,995 tests with zero
failures/errors/skips, actual suite/supervisor0 and8,985 exact start/success/stop
events for2,995 unique IDs. Timings are637.084 unittest /641.045 supervised
seconds. No Cargo target was created. It includes S024, private scalar returns
and numeric package definitions; it predates this query/index extension.
Original full1816/exit1 owner diagnostic failure is separately preserved. The
compatibility fix restores S_UNSUPPORTED for omitted access-mode results; it
changes no admitted owner program. Receipts are local under
`surface-batch-full-linux-20261118-local`; release retention remains pending.

S-INFER-004 private scalar returns and S-INFER-005 required numeric package
bodies retain their own native/cache qualification guides. S019-S024 resource
and match features remain delivered at their recorded pins. The independent
root Python numeric control and formal Lean machine keep their separate scope.

## Next main feature

Publish this checkpoint and verified board notice, close bounded #473, then
extend artifact numeric definitions with intrinsic Bool auxiliary parameters,
reusing the already implemented Source/private template checker. Freeze a useful
min/max toggle and exact nominal clients before relaxing the artifact gate. This
is proposed, not implemented. Keep arbitrary declared-domain/helper/import/
provider/effect/owning/view closures excluded until separately qualified. No new
transport schema, native generic ABI, nominal default or cache identity algorithm
is needed for the proposed builtin-only slice. Use focused checks while building;
repeat broad regression/retention at stable batches rather than each small step.

No complete language/database parity, production compiler, native theorem,
performance/size gain or minimum whole-agent2x improvement is established.
