-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis

/-- Check a rule constructor's remaining decidable premises in declaration order.
    The default instances let the expected conclusion determine the constructor's indices. -/
class Premises (rule conclusion : Sort u) where
  check? : rule → Option (PLift conclusion)

namespace Premises

@[macro_inline, default_instance] instance : Premises p p :=
  ⟨fun h => some ⟨h⟩⟩

/-- Inline the decision to keep later checks on the success branch. -/
@[macro_inline, default_instance] instance [Premises q r] [Decidable p] : Premises (p → q) r where
  check? apply_ := if h : p then check? (apply_ h) else none

/-- Require the parsed block to match the one named by the rule before checking its premises. -/
@[macro_inline] def matches? {R : α → Prop} {expected : α} [DecidableEq α]
    (actual : α) (rule : p) [Premises p (R expected)] : Option (PLift (R actual)) :=
  if h : actual = expected then h.symm ▸ check? (conclusion := R expected) rule else none

/-- Extract the value determined by the rule's conclusion. -/
@[macro_inline] def witness? {α : Type} {R : α → Prop} {value : α}
    (rule : p) [Premises p (R value)] : Option { x // R x } := do
  let ok ← check? (conclusion := R value) rule
  return ⟨value,ok.down⟩

/-- Check the remaining premises of a certificate constructor. -/
@[macro_inline] def construct? {α : Type} (rule : p) [Premises p α] : Option α :=
  (check? (conclusion := α) rule).map PLift.down

end Premises

end Vive.Analysis
