-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.FlatProjection
import ViveProofs.Typing.Producer.Suffix

/-! Only a literal insertion can observe a vacancy fact. A call
    need only agree about a table if a later insertion can inspect
    that table. Reachability here includes both exits of every step. -/
namespace ViveProofs.Typing.Producer.Observations
open Vive.Core Vive.Analysis
open Reachable
open VacantSuffix (Fact put? retain)

def table? : Instr → Option Nat
  | .step (.sput i (.lit _) _) .. => some i
  | _ => none

def children (code : Array Instr) (pc : Nat) : Result (List Nat) :=
  .ok <| match code[pc]? with
  | some (.step _ y n) => [y,n]
  | some (.jump k) => [k]
  | _ => []

def Next (code : Array Instr) (pc k : Nat) := ∃ xs, children code pc = .ok xs ∧ k ∈ xs

inductive Sees (code : Array Instr) (table : Nat) : Nat → Prop
  | here (put : code[pc]?.bind table? = some table) : Sees code table pc
  | prior (go : Next code pc k) (later : Sees code table k) : Sees code table pc

theorem Sees.reaches (h : Sees code i pc) (prev : Reach roots (children code) pc) :
    ∃ k, Reach roots (children code) k ∧ code[k]?.bind table? = some i := by
  induction h with
  | here put => exact ⟨_,prev,put⟩
  | prior go seen ih =>
    obtain ⟨_,hit,mem⟩ := go
    exact ih (.step prev hit mem)

def clear (code : Array Instr) (pc : Nat) (affected : Nat → Bool) :=
  (reachableFromRoots [pc] (children code)).toOption.any fun xs =>
    xs.all fun k => !(code[k]?.bind table?).any affected

theorem released (no : clear code pc f) (relevant : Sees code i pc) : f i = false := by
  unfold clear at no
  cases hit : reachableFromRoots [pc] (children code) <;> rw [hit] at no
  · contradiction
  obtain ⟨k,path,table⟩ := relevant.reaches (.root List.mem_cons_self)
  have mem := ((reachableFromRoots_exact hit).2.1 k).mpr path
  have free := List.all_eq_true.mp no k mem
  simpa [table] using free

noncomputable def focus (code : Array Instr) (pc : Nat) (v : Option Fact) : Option Fact := by
  classical exact v.filter fun f => decide (Sees code f.table pc)

private theorem focus_some (z : Fact) : focus code pc x = some z ↔ x = some z ∧ Sees code z.table pc := by
  classical
  simp [focus]

noncomputable def view (code : Array Instr) : Flat.Projection Fact where
  project := focus code
  weaker := by
    intro pc f
    cases eq : focus code pc f
    · exact .inl rfl
    exact .inr (focus_some _ |>.mp eq).1.symm

private theorem sees_put {pc : Nat} (hit : code[pc]? = some (.step op y n)) (pick : put? (some fact) op = some z) :
    Sees code fact.table pc := by
  unfold put? at pick
  simp only [bind,Option.bind] at pick
  split at pick <;> try contradiction
  split at pick <;> try contradiction
  rename_i valid
  exact .here (by simp [hit,table?,valid.1])

theorem put_focus {pc : Nat} (hit : code[pc]? = some (.step op y n)) : put? (focus code pc f) op = put? f op := by
  classical
  cases f
  · rfl
  rename_i v
  by_cases relevant : Sees code v.table pc
  · simp [focus,Option.filter,relevant]
  cases eq : put? (some v) op
  · simp [focus,relevant,put?]
  exact (relevant (sees_put hit eq)).elim

private theorem same {u v : Option Fact} (h : ∀ z, u = some z ↔ v = some z) : u = v := by
  cases u <;> cases v <;> first | rfl | exact (h _).mpr rfl | exact ((h _).mp rfl).symm

theorem focus_next (edge : Next code pc k) (eq : focus code pc x = focus code pc y) : focus code k x = focus code k y := by
  apply same
  intro z
  by_cases seen : Sees code z.table k
  · have old := Sees.prior edge seen
    simpa only [focus_some,old,seen,and_true] using Iff.of_eq (congrArg (· = some z) eq)
  simp [focus_some,seen]

def Keeps (code : Array Instr) (pc : Nat) (p q : CallFrame.Plan) (a b : Op) (side : Bool) :=
  ∀ i, Sees code i pc → CallFrame.keeps p i side a = CallFrame.keeps q i side b

theorem Keeps.retained (h : Keeps code k p q a b ok) (go : Next code pc k)
    (eq : focus code pc x = focus code pc y) :
    focus code k (retain x p ok a) = focus code k (retain y q ok b) := by
  apply same
  intro z
  by_cases seen : Sees code z.table k
  · have old := Sees.prior go seen
    have iff_ : x = some z ↔ y = some z := by
      simpa only [focus_some,old,and_true] using Iff.of_eq (congrArg (· = some z) eq)
    simp [focus_some,seen,retain,iff_,h _ seen]
  simp [focus_some,seen]

end ViveProofs.Typing.Producer.Observations
