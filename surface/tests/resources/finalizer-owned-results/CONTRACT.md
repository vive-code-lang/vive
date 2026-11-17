# Owner-producing designated cleanup — independent proposal

Four small Source/Core forecasts, frozen before targets. They are unrun hypotheses,
not an extension or relabeling of S016/S015 evidence. No compiler/specification,
numeric policy, syntax, Core opcode, native ABI or runtime change is here.

There is exactly ONE ordinary private Source resource R and one explicitly
mapped physical Core R. All sources acquire R, execute intentional dynamic
`Tiny(gate)` and explicitly settle with good_stop. Gate0 selects explicit normal
settlement; gate1 exposes the implicit designated finalizer path while R is held.
The guard is a deliberate runtime failure control, not an authoring arithmetic
mistake and not a request to alter numeric inference.

The pure Core provider consumes the original R and packs the same payload into a
fresh R OUTPUT FORMAL in repack_ok on Ok and repack_error on Err. This is new
occupancy in another Core place, not new allocation/external handle identity.
Both remain legitimate ordinary typed operations. The negative is designating
either as the automatic finalizer without consuming its new output duty.

- owner-on-ok: using bad_fin returning Result[R,Code] is proposed Source refusal.
- owner-on-error: using bad_fin returning Result[Done,R] is proposed Source refusal.
- ordinary-repack: using scalar good_stop, explicitly call the EXACT repack_ok
  operation above, match its fresh R and close it. Proposed Source/Core admission.
- copyable-nonzero-payload: designated payload_stop returns Result[Payload,Code]
  with copyable scalar Payload5. Explicit body still uses good_stop. Proposed
  Source/Core admission; cleanup must not be restricted gratuitously to Done0.

All four keep exactly the same public scalar entry API. CASES records independent
future Reference outcomes for the positives: gate0 true/[0,0], gate1 false/[],
held0. The negative implicit cleanup Core is predicted to refuse because fresh
R output is not discharged. Actual Source/provider/export/Core diagnostics and
first failures must be retained by Root before adopting an implementation.
No target or host behavior is asserted from these forecasts.

Minimal reusable Source condition: after complete nominal types/signatures and
Model are known, EVERY designated finalizer must have non-linear result:
`!model.linear signature.result`. Model.linear already examines BOTH Result
arms (Ownership/Model.lean72–75), resources, owned products and owning sums.
Retain existing exact taking input, owner-origin, visibility, provider mapping
and ordinary-exit checks; do not infer Source authority from physical equivalence.
This is a terminal-output condition, not a recursive cleanup chain/fixed point.
Do not globally forbid owner-producing operations or impose env.isScalar on all
cleanup payloads. Copyable records/named payloads require separate positive
admission/Core controls before any policy affecting them; this packet initially
qualifies only an existing scalar control, and grants no new record ABI.

The earliest existing pipeline hook is Ownership.Signatures.admit immediately
after Elaboration.environment (Pipeline31–35), where complete Source headers and
Model.infer(env) are available; no provider data is needed to detect linear
Source output. The existing global checkModule resource loop at Check573–579
currently verifies exactly one take R and Result shape but not linear output.
Use one shared/global predicate at the earliest authoritative Source check rather
than another iteration-only check. Preserve its remaining checks and downstream
Core admission. This packet prescribes no exact implementation layout or refusal
priority when another contract is already invalid.

Candidate diagnostic at the using function token:
“resource finalizer must consume its owner without returning an owned value on
either exit”. S_RESOURCE is a plausible existing category, not a qualified exact
code/message promise. Owner-on-error may expose an earlier existing restriction;
record that actual refusal before claiming this reduction isolates the new gate.

Root baseline recipe: check provider.vive with existing Core tool; query each
Source through the actual provider; for admitted cases export inline/shared and
check actual emitted Core. Do not run invalid Core or imply native unsafety.
After new Source gate, both designated-owned cases must refuse before emission;
ordinary-repack and copyable-nonzero-payload must still reach Core admission.
No loop, phase-family, incoming owner, grant, import, native or allocator matrix
is needed. The pre-existing phase-specific counterexample and receipts remain
unchanged; ORIGINS attributes its motivation without reusing a runtime result.
