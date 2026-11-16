# Second Fable review: checked contract reuse

The resumed owner-requested review completed at `92c1b259e` on November 16:
process 0, `is_error:false`, only `claude-fable-5-2` in model usage, maximum
effort, 17 turns. Its report and declared limits are
[retained separately](results/fable-resumed-review-20261116.json) from the earlier
quota-stopped attempt. Successful consultation does not validate the advice.

The reviewer explicitly did not read several key bodies, including Program,
Export, Prepare, Package and most native transport code. Some token splits and
ABI statements were estimates. Codex inspected the module implementation, and
a separate read-only reviewer checked the Core recommendations against current
source and primary documentation. No new model consensus or benchmark follows.

## The useful Surface gap

At `92c1b259e`, splitting the fused writer behind an imported scalar wrapper
rejects its private `Queued` sum: `S_UNSUPPORTED: named module outcomes require
scalar payloads`. The resolver checks qualified contracts; the provider preparer
has a second standalone-only consuming-variant gate. Both require attention.

Equal declaration text alone would not establish equal guarantees after linking:
qualified identities, visibility, binding authority and finalizer origin matter.
The first implementation therefore uses narrower S-MODULE-012: private,
same-module ordinary owning alternatives and private consuming-variant bindings
behind a closed value API. Public owning sums, imported carrier policies,
pending duties, nested outcomes and record metadata remain excluded.

It reuses `Resolve.Contracts`, `Provider.Prepare` and existing custody checking.
Independent controls reject an imported owner with the same physical Dirty
carrier but a different finalizer. Full-module `inspect` already exposes the
actual owning plans; another inquiry or host-side binder is unnecessary.

The [module packet](../../surface/tests/modules/private-owning-variants/CONTRACT.md)
records the earlier refusal and informed writer reuse. Its finite runtime passes
at `8b44b9d1e`: original six histories plus three separate cleanup controls,
18 Reference/36 native, six reused same-score faults detected; the later CloseErr7
holdout adds two Reference/four scripted native score observations. All129
commands have expected statuses, runner/supervisor0. No public owning ABI, OS
uncertainty, general resource guarantee or native theorem follows.

## Preserve cost findings without inventing a universal bound

Template/mapping130/133 loses to explicit Source103/105 on the recorded fixture.
That rejects this sidecar presentation as compression; it does not prove every
derivation scheme loses or prototype spelling is globally minimal. Shared
contracts may amortize setup, which must still be counted with lookup, teaching,
repairs and provider costs. Give Core equivalent factoring opportunities.

With fixed common provider P and Core client c, a half-cost gate requires
`s <= (c-P)/2`. Recorded cl100k P847/c1055 gives104. This conditional arithmetic
does not prove the resource family unreachable: stronger controls, guarantees
and task costs change the inputs. The already agreed minimum2x and complete
failure-inclusive accounting are not reopened. Review token splits and
expression-arm percentages remain estimates, not new runs.

The old inline S_LIMIT remains historical. The new module gate passes both
explicit strategies on current Lean output; emitted text alone was not enough.
No speed, deployment-size or complete agent-cost gain is claimed.

A separate admission-only factoring screen gives both sides one policy library:
Source policy/client863+43 tokens versus Core1044+55 (cl100k); o200k863+45 versus
1049+57. Common provider847/850 remains separate. The Core body is unchanged
apart from its adjacent provider import; both actual relative client imports are
counted. Its new wrapper native execution and static-guarantee matching remain
unrun, so this is not an acceptance ratio. The first rejected absolute-import
attempt is preserved separately. Sharing a complete policy on both sides is
also different from the review's proposed reusable public owning contract.

## Correct the Core recommendations

Host result carriers already exist: `Native/HostABI.lean` implements
`--value-root`, documented in `core/bench/host-results/`. `Native.prepareCallable`
also fuses selected wrappers/workers. Any further pilot must identify a missed
internal worker or package edge, comparing existing carriers, embedding/inlining
and LTO first. Preserve internal bool/int status distinctions, write-back,
sentinels, aliases, loans, staged publication and canonical adapters.

Target ABI facts are controls, not measurements. An indirect aggregate return
does not itself prove no benefit. Consult actual target code and execution under
[Microsoft x64](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention#return-values)
and [AAPCS64](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst#result-return)
rules before adoption.

Keep semantic root reasons complementary to physical linker maps. Reuse current
reachability/key lowering/package recipes on one useful workload and report
unexplained bytes. The proposed99%/2%/5% thresholds lack supporting measurements;
they are not project requirements.

Identical-body deduplication cannot replace representation-class sharing. Test
both only against a demonstrated gap after existing compiler/linker controls.
GCC documents [`-fipa-icf`](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html#index-fipa-icf);
LLVM [address-significance metadata](https://llvm.org/docs/Extensions.html#sht-llvm-addrsig-section-address-significance-table)
affects safe folding. Inspect objects rather than assuming all toolchains agree.
Preserve signatures, relocations, descriptors, provider/destructor/callback
identity and observable function addresses.

Expression match arms remain unimplemented. A later trial must preserve lexical
scope, evaluation, return/trap cleanup and authored origins through existing
statement lowering. Neither estimated source savings nor byte identity alone
establishes agent benefit. No new backend, runtime, object model or default is
selected by this review.
