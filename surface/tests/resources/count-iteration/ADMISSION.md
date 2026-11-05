# Intended admission migration and exclusions

These are reviewed **design predictions**, not observed compiler results. Root
confirmed the prospective R1 code precedence while this private packet was being
authored. The original scalar-only count packet and its receipts are not edited.

| Family | Old scalar-only count capability | Intended R1 |
| --- | --- | --- |
| Exact M1 unused ordinary private ExitResource with a valid selected terminal | S_RESOURCE | Checked with the real pinned provider; n0/1/4 return0, n5/MAX64 trap at the existing input guard, no resource events |
| Explicit one-owner retained helper and owning-caller sources in this packet | S_RESOURCE | Checked for the frozen histories, subject to ordinary Core/native admission |
| Exact old while20 control | Historical while admission/evidence remains at its own pins | Recheck unchanged against current tools; never report the historical run as fresh |
| Consumption on a backedge, break, continue or continuing endpoint; owner copy; helper finalization; abandoning caller return/propagation | S_RESOURCE from the old coarse exclusion | Still S_RESOURCE, now a genuine exact-custody failure in an otherwise eligible graph |
| Balanced acquisition inside any loop, including zero-trip and no-entry-owner loops | S_RESOURCE | S_RESOURCE as the bounded loop-profile prohibition; balancing the new owner does not make this a general custody-unsoundness witness |
| Using marker anywhere, including unused helper | S_SCOPE | S_SCOPE; R2 remains closed |
| No selected explicit terminal, pending/view nominal or private operation unit | S_RESOURCE from the old coarse exclusion | S_OPERATION as an unsupported profile before special dispatch |
| Ordinary owner plus readonly host or builtin Bytes/Words | S_RESOURCE from the old coarse exclusion | S_VIEW as a separately excluded mixture |
| Imported owner/count graph, multiple resource nominals, public owner boundary, owning sum | S_RESOURCE | S_RESOURCE as initial R1 scope exclusions, not invented custody counterexamples |
| Resource-role explicit CoreTarget instance | S_RESOURCE | S_RESOURCE in initial R1, including an otherwise ordinary selected representation; scalar-only explicit targets retain their existing admission |
| Index mutation, lexical escape, wrong nominal usage in eligible owner graph | S_RESOURCE from the old coarse exclusion | Existing S_CONTROL, S_NAME or S_TYPE respectively; count semantics unchanged |

M1 must use the byte-identical Source row from d577ad32a's
`resource-composition`, without adding an acquisition, helper or import to force
a previous refusal to stay green. Its while control changes only the public body.
The manual import-free full and selected run APIs in `migration/contract.json`
retain the established legacy scope distinction: full exposes Code/Done/N,
selected exposes N, and neither exports a private resource or prototype name.

`rejections/cases.json` embeds every complete offered file and records each file
again under `rejections/sources/<id>/`. The two representations must remain equal
when promoted. Cases labeled `genuine-custody` use the real ordinary Reader
provider and selected terminal, without forged metadata or bare missing-finalizer
setups. Cases labeled `unsupported-profile` demand a complete-graph preflight
before a specialized dispatcher; they are not proof of a supported custody rule.
The pending/operation case reuses the concrete existing `retire` source and
actual protocol provider, rather than asking a missing provider to refuse it.

All bodies, including unused and known-zero bodies, still typecheck. A private
`edit` helper may return ordinary scalar/outcome data while retaining its exact
owner, but cannot borrow an owning caller's permission to consume and return.
Conversely, the valid owning `early` positive-trip path may consume and return;
its separate zero-trip path must retain its trap cleanup responsibility. The
two exact zero-trip helper/caller sources are intentionally different.

The eligibility gate must classify nominal types, selected terminals, operation
roles and graph composition. It must not recognize the names Reader/ExitResource
as special authority. Passing R1 does not open imported owners, pending duties,
R2 scopes, resource-bearing alternatives, callback views or concurrent/async
cleanup. The broader RP families and SSH worked example remain independent
required work.
