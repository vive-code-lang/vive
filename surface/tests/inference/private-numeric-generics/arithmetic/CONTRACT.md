# Numeric-template arithmetic and false publication — pre-target packet

This packet uses ONLY existing S-INFER-003 private numeric templates and ordinary
checked unsigned Source arithmetic. No implementation or semantic change is
presumed. candidate.vive and the separately authored concrete-control.vive have
identical six concrete public entry contracts and independent12 literal histories.
Both complete programs should admit; deliberate dynamic failures must remain
executable traps rather than being reclassified as rejected Source. No target has
run for this packet. Original max/editor/package/bump-cache oracles stay unchanged.

bump[T](n:T)->T preserves Count0..2, Byte0..255 and Word0..MAX bounds. Inputs1,
254 andMAX-1 succeed at their upper boundaries2,255,MAX. Count2 andByte255 trap on
their narrow-domain intermediate3/256. WordMAX+1 must trap on full-word carry,
rather than publish its physical modulozero. All inputs are within their entry
contracts; a public input guard cannot explain any expected false row.

difference[T](a:T,b:T)->T uses one exact Word instance:0-1 underflows;MAX-MAX
succeeds and publishes0 with true status. zero_after[T](n:T)->T evaluates(n+1)
BEFORE multiplying0: Count0 succeeds with0; Count2 fails in the earlier sum even
though the final algebraic value would fit. Public run_wide explicitly converts
Count bump's result to Word AFTER the call: Count1 succeeds withWord2; Count2
still traps. The actual Count argument fixes T=Count. No expected-result context,
copyable default, implicit conversion or raw-word erasure may silently widen it.
The private helpers keep every parameter and result exactlyT; the broader
conversion is deliberately outside the template.

The concrete control writes each required helper with exact Count/Byte/Word
types, including Count bump inside run_wide. It is manually authored Source,
not generated from a compiler instance. This isolates existing arithmetic from
private template expansion without adding a separate Core word connector.
Five exact nominal template instances are forecast (three bump, one difference,
one zero_after); no physical machine-body/call-count sharing is required.

CASES separates Reference bool/words/held0 from complete native bool/words/raw
output expectations. Every false row must retain raw MAX-1 sentinel with no
published word; successfulzero must set raw0 and return true. WordMAX success
andMAX inputs must retain all64bits. Large values use canonical decimal strings
in the manual data; future harnesses decode them exactly before producing Lean
JSON-Nat input tapes or native decimal argv. This is transport decoding, never
recomputation of expected arithmetic. API Word upper bound follows existing exact
wire policy. Compare all outputs and raw output/canaries, never a packed score.

A later receiver may reuse the established host/receipt patterns, extending its
fixture declaration to concrete arity1/2 as required. No receiver, mandatory host
runtime, new ABI/grant, Source rule or Core instruction is introduced by this
freeze. Actual Source/API/Core admission must precede Reference/native execution;
retain first contradictory receipts and distinguish unsupported fixture from
compiler behavior if a baseline fails. Both inline/shared paths and O0/O2 are
future qualification choices, not observed results here. There is no callback
order/effect/lifecycle/signed/float/package/cache/compiler-proof/token/performance
or whole-agent claim in these finite arithmetic forecasts.
