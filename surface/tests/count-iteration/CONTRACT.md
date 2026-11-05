# Checked serial count iteration

**Independent intended contract, authored before implementation.** Parser,
checker, Reference/native and tokenizer qualification is unrun at this initial
packet revision. Preserve these original cases and record later observations
separately. Freeze this packet before code or paired specification edits.

The statement is `for i in 0..expression { body }`, with no trailing semicolon.
The start is exactly decimal token `0`. No inclusive ranges, arbitrary starts,
steps, iterator protocol, parallelism or host-element projection is introduced.
Evaluate the endpoint once in the prebinding environment, including its ordinary
guards, then capture it. Treat the bound as a stored/guarded value: n+n exceeding
its domain and division by zero trap before a first body return can occur; an
invalid constant conversion remains a compile-time rejection. Capture a fresh
hidden value even when the endpoint is a variable, so body writes cannot alias it. Visit 0 through captured_bound−1 in serial order.
Fallthrough and continue advance exactly once at a dedicated latch; break and
return do not advance. Nested control addresses the innermost loop. Appending
an increment to an ordinary while body is insufficient: continue skips it.

Endpoint/index types share one exact nominal domain. Use ordinary monomorphic
body/call/return/delayed-conversion constraints to completion, then require a
concrete numeric domain with lower bound zero and maximum <=4294967295. Body
uses may resolve an otherwise unannotated private endpoint, even with a literal
caller. Record a deferred range-domain obligation; do not guess an anonymous
literal domain or machine integer. Equal bounds do not unify distinct nominals.
Unresolved endpoints refuse S_INFERENCE; Bool/outcomes/nonzero domains refuse
S_TYPE. If implementing ordinary inference proves unsound/too broad, revise and
freeze a known-endpoint-only profile before code rather than silently changing
these intended admissions. Root has accepted the deferred-obligation policy.

Immutability belongs to the induction Binding identity, not its spelling or
Type. Install it in the body frame: same-frame declaration duplicates it;
nested lexical shadowing remains legal and mutable. A nested assignment that
resolves the original binding refuses S_CONTROL. Endpoint evaluation sees any
older same-named binding. The loop binding is unavailable afterwards. Scalar
copies/value parameters/returns remain ordinary values; this is no scalar loan.

A singleton 0..0 domain is valid. The compiler must not demand that synthetic
increment literal1 be a Source value of that singleton domain. On an executed
latch, index < bound <= domain_max establishes index+1 <= bound. Use checked
internal word/control lowering; preserve checks without exact evidence. No wrap
policy, optimizer guarantee or native theorem follows.

Always typecheck zero-trip bodies, including unknown calls, recursion and index
writes. Do not count the loop as terminal for return analysis, even with a
constant positive endpoint. Preserve existing source/call/slot/instruction
budgets; never unroll proportional to the endpoint.

Parsing may build this node independently; only normal Source scalar and
existing read-only-host profiles admit it. Raw CONTROL/internal flags refuse S_UNSUPPORTED. Scan the complete
Source graph, including unused imports/functions/prototypes, before special
profile dispatch: failure-scope markers refuse S_SCOPE, otherwise resources
refuse S_RESOURCE and unshadowed builtin Bytes/Words refuse S_VIEW. Domain names
Bytes/Words are ordinary nominals, resolved per lexical module. Existing while,
resource and span programs without this statement remain unchanged. No new
cleanup, owner, child-view, callback or scoped traversal support is promised.

`program.vive` and the complete explicit-while control embedded in `cases.json`
have equal declarations/public interfaces. Control loop bodies are separately
authored; mutable bounds use explicit snapshots and each continue has its own
increment. Pure helper tests never establish observable call counts. A later
scripted-provider/owner-state trace gate must check effectful endpoint evaluation
once before claiming it. Root still owns implementation and qualification.

The high entry returns on its first iteration: MAX32 is a finite entry/index
witness, not billions of iterations or evidence of the final MAX32 latch.
All literal guards/refusals use public false/[] with Fault null unless stated
otherwise. No expected answer was produced by executing a semantic oracle.

The host diagnostic uses pinned P/H, with only host_order_count replaced by
`  set result 2\n  return ok\n`. Actual Order storage is empty. Count2 is legal,
but the index0 path-length lookup must still ordinarily refuse and publish
Err(0) = public true/[0,0], rather than an unchecked read or domain trap. Honest
empty/one controls publish Ok(1). Public host closure is Order/Condition; the
checked imported provider retains all four schemas. `i<n` supplies no host
length, element-domain, stability or Sorted fact.

Ordering36 + controlled14 remain a later separately frozen range-only ablation,
with old while sources/answers unchanged and the separate CountMAX companion.
They are not run by drafting this packet. Main full/selected legacy API objects are frozen in cases.json; full includes
private declared inventory while selected replies keep their exact signature
closures. Module/host inspection, mapping and editor freshness need reviewed
receiver controls. Charge full actual source/helper/
provider/host closures equally against compact Core; include teaching/context/
repair costs in later agent trials. No count, performance, size, universal2x or
whole-agent gain is predicted.
