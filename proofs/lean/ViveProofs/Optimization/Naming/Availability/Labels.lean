-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Footprint
import Vive.Core.Typing.Delta.Calls

/-! Instruction labels have a stable occupancy on every visit, including repeated call actuals. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

/-- The status of a call actual at the entrance is specified by every matching formal. -/
def declared (q : Proc) (args : List Nat) (i : Nat) := ((args.zip q.args).lookup i).any (·.live)

def Actuals (s : Dynamic.Store Bool) (q : Proc) (args : List Nat) :=
  ∀ x ∈ args.zip q.args, s x.1 = x.2.live

theorem actuals (h : ∀ pair ∈ args.zip q.args, Typing.Formal g f q args pair.1 pair.2)
    : Actuals (mark f) q args := by
  rintro ⟨i,s⟩ mem
  have st : Typing.Holds f i s.live := (h _ mem).1
  cases eq : s.live
  · rw [eq] at st
    change f[i]? = some .vacant at st
    simp [mark,getElem!_def,st,occupied]
  rw [eq] at st
  obtain ⟨v,cell,yes⟩ := st
  simpa [mark,getElem!_def,cell] using yes

theorem Actuals.known (inputs : Actuals s q args) (has : (i,v) ∈ args.zip q.args) :
    s i = declared q args i := by
  unfold declared
  cases eq : (args.zip q.args).lookup i
  · have bad := List.lookup_eq_none_iff.mp eq _ has
    simp at bad
  obtain ⟨xs,ys,hit,_⟩ := List.lookup_eq_some_iff.mp eq
  rw [Actuals,hit] at inputs
  exact inputs _ (List.mem_append_right xs List.mem_cons_self)

/-- Fold captures in formal order, so a repeated actual receives the final effective write. -/
def after (i : Nat) (b : Bool) (a : Nat × SlotState) := if a.1 = i then occupied a.2 else b

theorem assigned (xs : List (Nat × SlotState)) (hi : i < f.size) :
    mark (applyChanges f xs) i = xs.foldl (after i) (mark f i) := by
  induction xs generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,v⟩ := p
    change mark (applyChanges (f.setIfInBounds j v) ps) i = _
    rw [ih (by simpa),List.foldl_cons]
    congr 1
    by_cases eq : j = i
    · subst j; simp [mark,after,getElem!_def,hi]
    simp [mark,after,getElem!_def,eq]

def callLabel (g : Env) (q : Proc) (args : List Nat) (ok : Bool) (i : Nat) :=
  (callWrites g q args ok).foldl (after i) (declared q args i)

theorem called (inputs : Actuals (mark f) q args) (hi : i < f.size) (has : (i,s) ∈ args.zip q.args) :
    mark (callFrame g f q args ok) i = callLabel g q args ok i := by
  rw [callFrame,assigned _ hi,inputs.known has]
  rfl

def labels (g : Env) (code : Array Vive.Core.Instr) : Value → Bool
  | .vacant => false
  | .result pc i ok =>
    match code[pc]? with
    | some (.step (.call n _ args _) ..) => callLabel g ((g.callee n).getD default) args ok i
    | _ => true
  | _ => true

theorem initially (g : Env) (code : Array Vive.Core.Instr) (cfg : CFG) :
    Dynamic.initial cfg (labels g code) = Dynamic.initial cfg tag := by
  funext i
  unfold Dynamic.initial
  split <;> rfl

theorem ordinary (p : Primitive op) (at_ : code[(pc:Nat)]? = some (.step op y n)) : Ordinary (labels g code) pc := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro i _
  simp only [labels,at_]
  split <;> try rfl
  rename_i h
  cases h; contradiction

theorem labelAt (at_ : code[(pc:Nat)]? = some (.step (.call name ts args ws) y n)) (target : g.callee name = some q) :
    labels g code (.result pc i side) = callLabel g q args side i := by simp [labels,at_,target]

end ViveProofs.Optimization.Naming.Availability
