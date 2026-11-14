# Pure signed scalar data in count loops (#420)

Independent scratch packet; Root owns implementation/specs and integration. Four
files freeze8 bounded manual histories and3 static controls. No target/compiler
execution, builds, tracked/index/HEAD changes or commits were performed.

Use existing for i in0..endpoint syntax, once-evaluated guarded/captured bounds,
immutable nominal index, serial order and dedicated continue latch. Data and
accumulators may use existing signed scalar domains/arithmetic. Body index use
in signed arithmetic is explicit S(i); its Count nominal is not silently unified
with S. Pure helpers preserve their ordinary checked scalar call semantics.

Endpoint/index domains retain the ACTUAL current contract: lower bound0 and upper
bound through18446744073709551615. The earlier u32 ceiling was already superseded
by the qualified full-word count slice. Do not refuse2^32 or narrow unsigned-only
programs. Signed-domain endpoints remain ineligible because they are not zero
based. Source from_signed explicitly converts S to Count before capture, retaining
all cross-sign and target-domain checks. No new Count default is selected.

This initial composition is a whole-program pure scalar signed/count graph only.
No records, sums/outcomes or RecordType/OutcomeType function boundaries anywhere,
even unused, are selected in a count-bearing signed graph. Preserve the earlier
#419 signed-sum-count refusal exactly. Record/outcome loop holdouts are later work;
no owner/provider/host/view or private-operation grant follows.

The eight manual cases use Count0..4 and cover zero trip, positive/negative
accumulation, negative-only result, intermediate failure before cancellation,
continue, break and a signed pure helper. All mathematical values and uint64
words are independent literal oracles. Trap pointer output remains987654321;
existing value-root false payload is0. CLIrun decodes the signed result domain;
raw build/Core observations remain words and unsafe JSON magnitudes remain exact
canonical decimal strings. No arbitrary C signed carrier/ABI is introduced.

Source/contract patterns were reviewed in the existing count fixture and compiler
source only. The prior full-word25-case packet is preserved historical control,
not new runtime evidence here. These finite loops do not execute huge endpoints,
prove observable helper call counts, or establish a native loop/compiler theorem.
No new Core operation, arithmetic relaxation, performance or whole-agent claim.

Suggested eventual Conventional fixture subject:
`test(surface): freeze pure signed count-loop histories`.
