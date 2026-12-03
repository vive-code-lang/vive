-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Script
import Vive.Compiler.Correspondence.Lexical.SmallStep.Tick
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! An internal call transfers its evaluated operands and descriptors
    into a new lexical activation. Its continuation resumes with the
    child's result and final state. Direct accesses and external
    operations use their ordinary reply relations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Borrowed (Definition Actuals Behavior Channel)
variable {ch : Channel}

structure Activation where
  local_ : Definition
  roots : Roots

def start (p : Borrowed.Program ch) (key : String) (xs : Actuals) : Code Activation (Option Packet) :=
  match p key with
  | none => .blocked
  | some d =>
    match d.decl.params.read xs with
    | none => .blocked
    | some (args,roots) => invoke ⟨d,roots⟩ d.decl.body args

def replies (p : Borrowed.Program ch) (calls : Behavior ch.carrier) : Responses Activation ch.carrier :=
  fun site => p.reply calls site.local_ site.roots

def dispatch (p : Borrowed.Program ch) : Dispatch Activation ch.carrier := fun site req args m c u =>
  match req with
  | .procedure name loans =>
    ∃ k d xs, site.local_.resolve name = some k ∧ p k = some d ∧ site.local_.decl.params.lends d.decl.params loans ∧
      d.decl.params.supply site.roots loans args = some xs ∧ c = start p k xs ∧ u = m
  | _ => ∃ v, replies p (p.tree 0) site ⟨req,args,v⟩ m u ∧ c = .done v

def Returns (p : Borrowed.Program ch) : Behavior ch.carrier :=
  fun k xs m val s => Finite (dispatch p) (start p k xs) m val s

variable {p : Borrowed.Program ch}

@[simp] private theorem blocked : ¬Run supply .blocked a v b := by intro h; cases h

theorem run_start : Run (replies p calls) (start p k xs) m val final ↔ p.activation calls k xs m val final := by
  cases src : p k
  · simp [start,Borrowed.Program.activation,src]
  · rename_i d
    cases supplied : d.decl.params.read xs
    · simp [start,Borrowed.Program.activation,src,supplied]
    · rename_i pair
      obtain ⟨ws,roots⟩ := pair
      simp [start,Borrowed.Program.activation,src,supplied,Run.invoke,replies,and_assoc]

theorem answers : Answers (dispatch p) (replies p p.produces) := by
  intro site req args m child s v z open_ answer
  cases req
  case procedure =>
    obtain ⟨k,d,xs,found,declared,roles,provided,rfl,rfl⟩ := open_
    exact ⟨k,d,xs,found,declared,roles,provided,Borrowed.Program.produces_iff.mpr (run_start.mp answer)⟩
  all_goals
    obtain ⟨_,effect,rfl⟩ := open_
    obtain ⟨rfl,rfl⟩ := Run.value.mp answer
    exact effect

theorem satisfies (source : Borrowed.includes calls (Returns p)) : Satisfies (dispatch p) (replies p calls) := by
  intro site req args v a b ok
  cases req
  case procedure =>
    obtain ⟨k,d,xs,found,declared,roles,provided,run⟩ := ok
    exact ⟨_,_,⟨k,d,xs,found,declared,roles,provided,rfl,rfl⟩,source run⟩
  all_goals exact ⟨.done v,b,⟨v,ok,rfl⟩,.refl⟩

private theorem tree (n : Nat) : Borrowed.includes (p.tree n) (Returns p) := by
  induction n with
  | zero => intro _ _ _ _ _ h; contradiction
  | succ n ih =>
    intro _ _ _ _ _ h
    exact Run.finite (satisfies ih) (run_start.mpr h)

theorem returns_iff : Returns p name args m val final ↔ p.produces name args m val final := by
  constructor
  · intro run
    exact Borrowed.Program.produces_iff.mpr (run_start.mp (Finite.run answers run))
  · rintro ⟨k,h⟩
    exact tree k h

end SmallStep

end Vive.Compiler.Correspondence.Lexical
