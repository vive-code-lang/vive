# Informed complete-assignment propagation variant

Root owns selection/integration. This scratch-only Source was authored after the
primary422-lexeme fixture freeze at11b21466f6b7d702e3c7f56f70e8b258e0e1b100.
It neither replaces that fixture nor adds a new oracle or admission grant.

`program.vive` retains all declarations/signatures, the four using keep
acquisitions, count endpoint, continue/break policy, identity selection, B guard
and total accumulation. Each loop iteration now starts `sample:Byte := 0;`.
Each branch assigns a complete existing operand, e.g. `sample = read(a)?;`.
The guard and addition consume that scalar. The work Result, inner Result match
and post-loop work match disappear. D/C/B/A still close explicitly using `?`,
and success returns the accumulated total.

No new spelling is invented. The existing postfix parser accepts `?`; the
failure-scope planner explicitly allows it as the complete expression of a bind
or assignment, including statements inside branches. This is static source
review only, not an executed parser/admission or native result. A nested operand
such as `total = total + Total(read(a)?);` is not proposed.

On read refusal, complete assignment propagation now requests an immediate
ordinary error exit and existing keep cleanup of D/C/B/A. The primary stores the
same error, breaks, then explicitly returns that error and requests the same
cleanup. The intervening primary steps have no provider calls. Therefore the
candidate obligation is exact equality of returned error, including Err0,
ordered read/close events, finalization counts, live flags and trap output words.
A malformed read payload still guards before it can become a Source scalar.
The same B guard still traps while all four owners are live. Consuming close
refusals remove the selected owner before propagating, retaining the same first
close cause and never repeating that owner's close.

Reuse exact frozen inputs at11b21466f6b7d702e3c7f56f70e8b258e0e1b100:

- `surface/tests/resources/count-four/scopes/REUSED-CASES.json`:the original12
  histories, every expected numerical/event/custody field unchanged.
- `surface/tests/resources/count-four/scopes/ADDITIVE-CASES.json`:the separately
  frozen Count3/mode0 holdout, including its manual51 and unread D.
- Existing stack-four library/model/observer and count-four caller shim remain
  unchanged; no provider/native ABI, file protocol or error-policy default is added.

No new case, negative, grammar or runtime profile is selected. Existing
same-policy/all-acquisitions-marked/actual-count eligibility, mixed-unmarked
cap1, no loop acquisition, exact loop custody and one-owner helper/provider-call
boundaries remain. Root must independently check complete Source/Core admission
and actual behavior before claiming this informed variant equivalent.

The independent scanner imports no compiler and counts complete authored Source,
including declarations and the explicit version's helper. It excludes comments,
whitespace and syntheticEOF; these are lexical units, not model tokens:

| Source | Lines | Bytes | Authored lexemes |
| --- | ---: | ---: | ---: |
| Explicit409,1b40c7981b80b33f6a30cf11b81c4e13f92a626e |96|3065|695|
| Frozen primary410,11b21466f |51|1369|422|
| Informed propagation variant |39|1107|346|

The candidate removes76 authored lexemes from the primary and349 from the
explicit Source. Provider/context/tool/edit cost, model tokens, runtime and
whole-agent efficiency are unmeasured; no gain in those units is claimed.
`count_authored.py` exits0; COUNTS.json records the inspected source-only counts.
No Source/Core/native checks, builds, tracked/index/HEAD edits or Rust outputs
were made by this role.

No commit authority. Suggested eventual Conventional fixture subject:
`test(surface): retain informed count propagation variant`.
