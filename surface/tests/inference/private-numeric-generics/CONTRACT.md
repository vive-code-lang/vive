# Private numeric templates — independent forecast only

The candidate `[T]` syntax is PROPOSED and requires Root design validation. In this
packet it means one NumericDomain binder on a private helper, arbitrary bounded
arity of explicit T value parameters and exact T result. Private uses existing
absence of pub; this proposes no new private keyword. None of these files is
claimed to have parsed or checked. No implementation, runtime, package, tool or
spec edition is delivered here.

Five Source files plus one ordinary word Core control keep the comparison small:

- candidate: one max body instantiated at Count0..2, Byte0..255 and distinct
  Twin0..2. Public wrappers remain concrete. Two repeated Byte calls and one
  literal-only call with Byte RESULT context exercise instance reuse/inference.
- concrete-control: independently written max_count/max_byte/max_twin bodies with
  exact corresponding public wrappers; no substitution/compiler generated them.
- core-control: three explicit private Source-domain bindings to ONE manually
  authored monomorphic word max. This factors physical work while preserving
  exact Source contracts and API. It neither recreates Core generics/R3 nor proves
  generic Surface lowering is unnecessary.
- mixed-actuals: Count/Twin in one call must conflict despite equal ranges. The
  helper is deliberately named choose to avoid a max-only special permission.
- per-instance-literal: Byte255 may fit, Count255 does not. All requested closed
  bodies must be checked regardless of declaration/first-call order.

CASES freezes eight simple full-word publication examples and isolated negative
snippets for Bool KIND, unresolved literals, unmarked monomorphic calls and public
templates. Bool-kind uses pick returning a without numeric comparison so its
refusal cannot be explained merely by max's < operation. No exact new diagnostic
code or unrun message priority is promised. The old unmarked monomorphic conflict
must remain refused; explicit opt-in alone introduces a per-call T variable.

This packet expects result context to determine T for run_literals, while an
unused unannotated max(0,0) binding stays unresolved. That policy and `[T]` spelling
remain explicit decisions for Root BEFORE implementation; they are not inferred
from passing targets. Budget/unused-template/recursive-growth policies likewise
must be frozen before admission. All selected instances use canonical defining
origin plus exact nominal tuple; Count and Twin stay distinct checked instances.
There are six authored generic call sites, four Byte, including two in repeated.
These are pre-optimization provenance counts, not unique native-body/call counts.

Argument-order and overflow entries are separate GUIDES, not new runtime cohorts.
Left/right callback values/events are independent literals, but no observer or
new host ABI is supplied. Later argument failure preserves earlier actual work;
repeated calls must not erase effects of evaluating their arguments. Native helper
entry/cleanup cannot be inferred from final scalar results. The generic body is
pure; that does not make caller actuals pure. A future observer must actually emit
and record those callbacks, matching the same concrete helper control. Bump/word
carry controls preserve existing intermediate/domain failure; they are not max
behavior claims or a numeric-policy proposal.

Initial exclusions remain public generic boundaries, provider/framed/forwarding
templates, resource/record/host/view/borrow T, effectful generic bodies and generic
recursion. Ordinary concrete providers in the FACTORING CONTROL are not generic
templates. All existing Core instance/custody rules and private monomorphic
inference remain unchanged. No new IR, representation, dictionary, implicit
conversion or automatic semantic sharing is proposed by this fixture.

Root should first freeze the accepted design, save old-tool refusal/control
baselines, then qualify actual inferred closed instances and both Core call modes.
Use the same eight words against all three treatments and check exact API equality.
Keep generated instance metadata/original body/call origins distinct, preserve
normal edit/package invalidation and existing clone/expansion budgets. Wider
agent-task/token/compiler/native-cost comparison requires matched whole-task
controls; this small packet establishes no gain or unique optimal mechanism.
