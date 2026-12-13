-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Calls
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Suffix

/-! The call reader processes each actual and the corresponding
    formal together. First resolve literals and places, then bind
    their indices against one frame for type inference. -/
namespace ViveProofs.CoreSyntax.Policy.Transport.Arguments
open Vive.Core Check Elaboration
open Types (Each)

abbrev Actual := Nat × Option CallWindow

section
open Text

private theorem previousBracket (h : Suffix s i (c :: rest)) :
    s.revFindAux (· == '[') ⟨i + c.utf8Size⟩ =
      if c = '[' then some ⟨i⟩ else s.revFindAux (· == '[') ⟨i⟩ := by
  have nz : (⟨i + c.utf8Size⟩ : String.Pos) ≠ 0 := by
    intro h
    have := c.utf8Size_pos
    have byPos : i + c.utf8Size = 0 := String.Pos.mk.inj h
    omega
  rw [String.revFindAux, dif_neg nz]
  simp only [h.prev, h.char, beq_iff_eq]

private theorem skipBounds (xs : List Char) (h : Suffix s i xs) (plain : '[' ∉ xs) :
    s.revFind (· == '[') = s.revFindAux (· == '[') ⟨i⟩ := by
  induction xs generalizing i with
  | nil => simp [String.revFind, String.endPos, h.empty]
  | cons c xs ih =>
    simp only [List.mem_cons, not_or] at plain
    rw [ih h.tail plain.2, previousBracket h, if_neg (Ne.symm plain.1)]

/-- Separating call bounds preserves the entire parent, including bracket
    characters and multibyte scalars inside a quoted operand. -/
theorem split_window (base args : String) (plain : '[' ∉ args.toList) :
    let bounds := "[" ++ args ++ "]"
    splitActual (base ++ bounds) = (base, bounds) := by
  let tail := args.toList ++ [']']
  let s := base ++ ("[" ++ args ++ "]")
  have full : Suffix s 0 (base.toList ++ '[' :: tail) := by
    simpa [s,tail,String.toList,String.data_append] using Suffix.start s
  have pivot : Suffix s (width base.toList) ('[' :: tail) := by simpa using full.advance
  have last := (show Suffix s _ (args.toList ++ [']']) from pivot.tail).advance
  have close : s.back = ']' := by
    rw [String.back, String.endPos, last.size, width_cons, width_nil, Nat.add_zero, last.prev, last.char]
  have at_ : s.revFind (· == '[') = some ⟨width base.toList⟩ := by
    rw [skipBounds tail pivot.tail (by simpa [tail] using plain), previousBracket pivot, if_pos rfl]
  change splitActual s = _
  rw [splitActual, close, at_]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Option.getD_some]
  apply Prod.ext
  · simpa using full.extract
  · have rest : Suffix s (width base.toList) (('[' :: tail) ++ []) := by simpa
    simp only [String.endPos, pivot.size]
    exact rest.extract

end

inductive Input (records : List Record) (d : Proc) (ln : Line) (callee : Proc) : String × Slot → Option String → Prop
  | omitted : Input records d ln callee ("_",f) none
  | place (b : Builder) (literal : b.literal d ln (splitActual text).1 = .ok (s,value))
      (typed : PlaceOperands.actual records d ln s.toBuilder value (some f) (callee.valueInputs.contains f.name) = .ok (v,name)) :
      Input records d ln callee (text,f) (some (name ++ (splitActual text).2))

inductive Index (frame : Proc) : Option String × Nat → Operand → Prop
  | discard : Index frame (none,pos) .discard
  | slot (hit : (OperandScope.ofProc frame).callActual name pos = .ok (i,w)) : Index frame (some name,pos) (.place name i w)

/-- Lowering can open a local descriptor and pass it whole. A projection
    still present on the call must come from that operand, even when an
    element or byte loan changes the physical slot. -/
inductive Projection : Operand → Actual → Prop
  | whole : Projection op (j,none)
  | carry : Projection (.place name i w) (j,Elaboration.projection w stride)

def Projected (input : (Operand × Slot) × Nat) := Projection input.1.1

def Wired (rs : List Record) (d : Proc) (ln : Line) (methods : MethodLookup) (callee : Proc)
    (xs : List String) (ts inferred : List Ty) (actuals : List Actual) :=
  ∃ names : List (Option String), ∃ frame operands,
    Each (Input rs d ln callee) (xs.zip callee.args) names ∧
    Each (Index frame) names.zipIdx operands ∧
    callTypes callee (.ofProc frame) ts (operands.map Operand.actual?) methods = .ok inferred ∧
    Each Projected (operands.zip callee.args).zipIdx actuals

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
