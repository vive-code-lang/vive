-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Order
import ViveProofs.Renderer.Views.Active
import ViveProofs.Renderer.ExpressionTypes

/-! The C dispatch evaluates its scoped count once on live operands
    without changing any worker slot or byte. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Workers (WordVal)
open C.Scalar (Expr Lookup)

theorem estimate_value {limit cursor : Expr} {get : Lookup} (hi : WordVal get limit n) (lo : WordVal get cursor i) :
    WordVal get (estimate limit cursor) (if i.toNat < n.toNat then n-i else 0) := by
  have gt := (eval_binary .gt hi lo).trans (Words.gt n i)
  have sub := (eval_binary .sub hi lo).trans (Words.sub n i)
  have zero := eval_literal (get := get) (n := 0) (t := .int) (by decide)
  have sel := Renderer.choose gt sub zero
  change Eval get _ .u64 (C.Scalar.CType.u64.convert _) at sel
  by_cases lt : i.toNat < n.toNat <;> simpa [estimate,WordVal,lt,Workers.word_cast] using sel

theorem estimateArguments (st : Storage vars.length m s cs locs) [Named locs vars] {e : Expr}
    (valid : ready vars (.step (.cmp op x y) yes no) e) (a : readArg s x = .ok l) (b : readArg s y = .ok r) :
    ∃ n, C.Views.value (C.Views.lookup vars cs) e = some n := by
  unfold ready at valid
  split at valid <;> try contradiction
  rename_i same
  cases same
  obtain ⟨eq,_,which⟩ := valid
  rw [eq]
  rcases which with ⟨l,h⟩ | ⟨h,l⟩
  · exact ⟨_,integer (estimate_value (st.arg b h) (st.arg a l))⟩
  · exact ⟨_,integer (estimate_value (st.arg a h) (st.arg b l))⟩

theorem estimateRead (typed : Core.Typing.WellTyped p root notes) (controls : Typed.Dispatch p root notes)
    (act : Typed.Active p root notes policy q start pc s) (src : q.code[pc]? = some ins)
    (st : Storage vars.length m frame cs locs) [Named locs vars]
    (operand : ∀ {a x}, readArg s a = .ok x → ∃ v, readArg frame a = .ok v)
    {e : Expr} (valid : ready vars ins e) :
    ∃ n, C.Views.value (C.Views.lookup vars cs) e = some n := by
  cases ins <;> try contradiction
  rename_i op _ _
  cases op <;> try contradiction
  obtain ⟨_,op,_⟩ := activeStep (m:=m) (op := .cmp _ _ _) rfl typed controls act src
  obtain ⟨_,a,run⟩ := Result.bind_ok op
  obtain ⟨_,b,_⟩ := Result.bind_ok run
  obtain ⟨_,left⟩ := operand a
  obtain ⟨_,right⟩ := operand b
  exact estimateArguments st valid left right

theorem chooses (typed : Core.Typing.WellTyped p root notes) (controls : Typed.Dispatch p root notes)
    (act : Typed.Active p root notes policy q start pc s) (src : q.code[pc]? = some ins)
    (st : Storage vars.length m frame cs locs) [Named locs vars]
    (operand : ∀ {a x}, readArg s a = .ok x → ∃ v, readArg frame a = .ok v)
    {t : C.Views.Ordered} (valid : ready vars ins t.count) :
    ∃ label, t.choose (C.Views.lookup vars cs) = some label ∧ (label = t.yes ∨ label = t.no) := by
  obtain ⟨n,eval⟩ := estimateRead typed controls act src st operand valid
  simp only [C.Views.Ordered.choose,eval,Option.bind_eq_bind,Option.some_bind]
  cases t.takes n <;> simp

end ViveProofs.Renderer.Views.Group
