# Smallest typed one-owner check — Root-selected, no implementation

DECISIONS.md is the final pre-implementation record. This note retains the
source rationale, not executed qualification evidence.

Use the existing ownership walk's actual live Binding tuple for NEW mixed
functions. Do not change the ordinary global two-owner profile or infer
ownership from names, empty layouts, owner_type hints or return-word width.

Source basis: surface/compiler/core_calls.py (OwnerCall, TransitionCall and
VariantCall), checking.py:121-135 and :337 (resolved result/owns), and
ownership.py:25-29, :35-83 and :93-149 (typed call closure and live-state walk).

- OwnerCall.mode=acquire binds an acquisition Result[Resource,Code]. The call
  checks existing live duties; its selected match arm adds the actual owner.
- TransitionCall is an OwnerCall subclass with mode transition, returned owner
  fields and explicit consumed/replacement custody.
- An owning VariantCall can produce a stored owning alternative or payload
  owner without OwnerCall.mode=acquire. Prepared fn.result is resolved;
  checked.owns(fn.result) recognizes OutcomeType resource fields. Bind/match
  operations move exact duties between stored alternatives and payload owners.
- A scalar Source helper may acquire/settle internally. Its scalar result is
  insufficient evidence. Existing ownership.py computes a transitive helper
  closure from checked.calls, seeded only by OwnerCall.acquire. The NEW profile
  closure must also seed typed transitions and owning-variant producers from
  their matched plans/resolved results, never an optional optimizer summary.

Root selected at most ONE SIMULTANEOUS Source owner in each new mixed function,
not a total-acquisition bound or a global restriction on every function. Check
actual added duties too, covering stored alternatives and selected variant
owners. While an owner is live, producer-helper calls are outside this profile.
Ordinary acquiring-helper refusal stays S_RESOURCE; a second direct acquire
which ordinary two-owner custody allows becomes S_SCOPE at that call.

Pass closed profile data within the existing ownership walk. Collect prospective
new-profile violations and select them only after complete ordinary pattern/
type/custody validation succeeds. No new callback or second custody authority.
Do not set _ownership_validated=True on a prepared object to reuse entry_observer:
it requires complete normal admission and forbids prospective failure callbacks.
Final fresh ordinary Checked custody validation remains mandatory. No public fact
callback, global AST flag or persisted typed identity is introduced.

The six sources in admission.json isolate the three selected causes:
- A01 places the second direct acquire AFTER the scalar pattern, so an earlier
  taking-prefix exclusion cannot mask it. Each selected owner is explicitly
  settled; only marked h remains on prospective failure from close(other)?.
- A02's scalar helper acquires/closes its own owner, but is called with h live.
  The existing helper closure selects S_RESOURCE at that helper call. The helper
  alone has ordinary legal custody; a scalar-only API does not make the call safe.
- A03 closes then returns in a conditional prefix. Its false branch alone
  reaches the pattern with h live. Ordinary custody has no disagreeing continuing
  states; the first-profile taking-prefix exclusion selects S_SCOPE at close.

Before-acquisition, after-close and nested patterns are temporary initial
placement exclusions. The root-defined mixed pattern must be a direct statement
after its marker; after is NOT adjacent. Pure/fallible scalar prefixes and
retained Result binds are positive controls. Any typed explicit consuming-owner
operation in the prefix is outside this first slice, even if its branch returns.
Use actual call plans/bindings, not a textual close_reader heuristic.

Unmarked helpers and old nonmixed/imported profiles retain their rules. A helper
called before acquisition or after consumption does not violate the one-live
bound merely because its closure acquires. The finite native observer's one-open
limit is only a fixture limitation; the admission-only controls do not use it.

Owning-variant/transition producer closure coverage is METADATA-ONLY in this
packet: real representations and required seeds were source-reviewed, but no
fully valid matched owning-variant Source control is supplied. R07's genuine
VariantCall PATTERN refusal does not fill that gap; missing-provider refusal
cannot count. Do not fabricate a provider/interface to claim otherwise.

Capture raw Node IDs only inside check_parsed AFTER its actual parse, since
Graph's standalone probe reparses. Retain exact function/node/tag associations,
one-use validation, global raw-before-clone/final budgets and fresh final types.
Source duties are checked against declared Core metadata; this establishes no
provider purity, absence of hidden Core/foreign allocation or native theorem.
