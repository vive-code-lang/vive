# Two retained word-collection calls

Unbuilt scratch implementation proposal. No tracked edits or targets run.
Suggested subject: `feat(surface): bind two retained word collections`.

Actual owner/query authority is the existing Catalog of checked Core procedures,
not a new OwnerBinding object. Catalog.select instantiates checked formals without
losing loan/exit flags; matchInputs maps exact names/types one-to-one. The saved
Root signature query exits0 and records vector_append<word>, vec/donor both edit,
empty success/failure payloads, both owners present in entry/ok/err. Querying a
signature is not runtime qualification or execution permission.

IMPLEMENTATION.patch changes three files. Signatures.retainedPairHeader is ONLY
Source preflight eligibility: private explicit provider body, no annotated task
effect, exactly two ordinary synchronous resource inputs, both edit, singleton
scalar Result payloads. ordinaryInputs itself and every Source-body invocation of
its one-owner cap stay unchanged. Provider.prepare bypasses its EARLY cap only
for this candidate; successful binding still requires real checked Core facts.

Provider.bindOwned separately requires EXACTLY two Core formals, both incoming,
present on BOTH ordinary exits, no loans, both physical word buffers. No scalar
extras/outputs or owning/tagged/pending/borrowed/host/other generic carriers enter
this initial profile. It selects each formal by exact checked NAME and CARRIER,
then uses existing matchInputs for one-to-one completeness. The old unique-carrier
mapping and all old single-owner/scalar paths remain unchanged. Existing oneEdge
already removes EVERY retained edit input from output candidates and reconstructs
singleton Done/Refused values. No new ABI, IR or lowerer is needed.

The shared Source eligibility helper also marks just these private prototypes in
Ownership's context AFTER the normal pipeline has completed checked provider
binding. It is not a caller-supplied permission bit or an unforgeable certificate.
This avoids applying new pair restrictions to unrelated operation/provider paths.
No Pipeline signature or public option is added.

After evaluating ALL actuals as before, Check resolves both names through current
local bindings into actual live Duty.identity values. It requires exact Source
nominal types, ordinary finalizable resources, no staged operands and locally
OWNED duties. Duplicate identities (including repeated names or rebinding tricks)
refuse before emitted Core. It changes neither duty list nor order. Core both-exit
retention is DISTINCT from Duty.retained: borrowed incoming Source edit/view
formals are intentionally excluded AS ACTUALS in this first slice; unrelated
retained duties elsewhere in the caller are unaffected. Existing keep/replace
policy on ordinary owned local duties is permitted and unchanged. The same
Core carrier never proves Source nominal equality or foreign backing disjointness.

The actual lowerer already places multiple resource actuals through CallPlan.inputs
and removes duties only for take modes. Both edit owners therefore retain their
original cleanup links, and normal/raw cleanup remains reverse acquisition order.
Finalizer authority still comes from each exact Source resource declaration and
its checked both-exit-consuming Core mapping. No Source body with two incoming
owners, public owner ABI, owner-result/take transition, general loans, count/loop
permission, or owned-element transport is added.

Open validation work belongs to Root: actual collection controls/direct append,
empty/nonempty donor, capacity/no-growth/growth/refusal, reversed formal order,
missing/wrong/duplicate formals, alias actual, Source retained-formal exclusion,
wrong Source nominal, Core no-loan/both-retained masks and ordinary/raw LIFO cleanup.
The runtime agent owns all Source actors/manual data; this drafting agent will
not edit those files. No performance or whole-agent authoring gain is measured.
