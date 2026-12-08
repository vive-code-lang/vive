-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration
import ViveProofs.CoreSyntax.Types.Expression

/-! The call reader processes each actual and the corresponding
    formal together. First resolve literals and places, then bind
    their indices against one frame for type inference. -/
namespace ViveProofs.CoreSyntax.Policy.Transport.Arguments
open Vive.Core Check Elaboration
open Types (Each)

abbrev Actual := Nat × Option CallWindow

def base (text : String) := if text.contains '[' then text.takeWhile (· != '[') else text
def restored (text place : String) := if base text == text then place else place ++ text.drop (base text).length

inductive Input (records : List Record) (d : Proc) (ln : Line) (callee : Proc) : String × Slot → Option String → Prop
  | omitted : Input records d ln callee ("_",f) none
  | place (b : Builder) (literal : b.literal d ln text = .ok (s,value))
      (typed : PlaceOperands.actual records d ln s.toBuilder (base value) (some f) (callee.valueInputs.contains f.name) = .ok (v,name)) :
      Input records d ln callee (text,f) (some (restored value name))

inductive Index (frame : Proc) : Option String × Nat → Operand → Prop
  | discard : Index frame (none,pos) .discard
  | slot (hit : (OperandScope.ofProc frame).callActual name pos = .ok (i,w)) : Index frame (some name,pos) (.place name i w)

def Wired (rs : List Record) (d : Proc) (ln : Line) (methods : MethodTable) (callee : Proc)
    (xs : List String) (ts inferred : List Ty) :=
  ∃ names : List (Option String), ∃ frame operands,
    Each (Input rs d ln callee) (xs.zip callee.args) names ∧
    Each (Index frame) names.zipIdx operands ∧
    callTypes callee frame ts (operands.map Operand.actual?) methods = .ok inferred

theorem collect {x : List α} {f : α → σ → Result (ForInStep σ)} (steady : σ → γ) (proj : σ → Array β) (rel : α → β → Prop)
    (ok : forIn x init f = .ok out)
    (each : ∀ a s t, f a s = .ok t → ∃ v y, t = .yield v ∧ steady v = steady s ∧ proj v = (proj s).push y ∧ rel a y) :
    steady out = steady init ∧ ∃ ys, (proj out).toList = (proj init).toList ++ ys ∧ Each rel x ys := by
  induction x generalizing init with
  | nil => cases ok; exact ⟨rfl,[],by simp,.nil⟩
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,step,ok⟩ := Result.bind_ok ok
    obtain ⟨s,y,rfl,same,put,rel_⟩ := each _ _ _ step
    obtain ⟨kept,ys,eq,rest⟩ := ih ok
    exact ⟨kept.trans same,y::ys,by rw [eq,put]; simp,.cons rel_ rest⟩

theorem gathered {x : List α} {f : α → σ → Result (ForInStep σ)} (steady : σ → γ) (proj : σ → Array β) (rel : α → β → Prop)
    (ok : forIn x init f = .ok out) (empty : proj init = #[])
    (each : ∀ a s t, f a s = .ok t → ∃ v y, t = .yield v ∧ steady v = steady s ∧ proj v = (proj s).push y ∧ rel a y) :
    steady out = steady init ∧ Each rel x (proj out).toList := by
  obtain ⟨same,ys,eq,all⟩ := collect steady proj rel ok each
  rw [eq,empty]
  exact ⟨same,all⟩

theorem width (h : Each rel xs ys) : ys.length = xs.length := by induction h <;> simp_all

theorem indices {frame : Proc} {xs : List (Option String × Nat)}
    (ok : xs.mapM (fun (actual,pos) => do
      let some n := actual | return Operand.discard
      let (i,w) ← (OperandScope.ofProc frame).callActual n pos
      return Operand.place n i w) = .ok operands) : Each (Index frame) xs operands := by
  refine ((Types.each_iff _).mp ok).imp ?_
  rintro ⟨opt,pos⟩ _ o run
  cases opt with
  | none => cases Except.ok.inj run; exact .discard
  | some v =>
    obtain ⟨⟨i,w⟩,lookup,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    exact .slot lookup

end ViveProofs.CoreSyntax.Policy.Transport.Arguments
