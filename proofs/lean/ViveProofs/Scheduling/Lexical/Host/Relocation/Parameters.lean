-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Relocation.Regions
import Vive.Compiler.Correspondence.Lexical.Borrowed.Supply

namespace ViveProofs.Scheduling.Lexical.Host.Relocation
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Borrowed (Actual Formals)

variable (f : Nat → Nat)

def actual : Actual → Actual
  | .word w => .word w
  | .view b => .view (descriptor f b)

def roots (ctx : Roots) : Roots := fun n => (ctx n).map (descriptor f)

private def name (ctx : Roots) (n : String) (b : Borrow) : Roots := fun x => if x = n then some b else ctx x

private theorem named (ctx : Roots) :
    name (roots f ctx) n (descriptor f b) = roots f (name ctx n b) := by
  funext z; by_cases h : z = n <;> simp [name,roots,h]

theorem read (fs : Formals) : fs.read (xs.map (actual f)) = (fs.read xs).map (Prod.map id (roots f)) := by
  induction fs generalizing xs with
  | nil => cases xs <;> rfl
  | cons param fs ih =>
    cases xs with
    | nil => cases param <;> rfl
    | cons x xs =>
      cases x <;> cases param <;> try rfl
      case word.word =>
        simp only [List.map_cons,actual,Formals.read,ih]
        cases Formals.read fs xs <;> rfl
      case view.view b n ty =>
        simp only [List.map_cons,actual,Formals.read,ih,medium]
        split
        · cases Formals.read fs xs with
          | none => rfl
          | some pair =>
            exact congrArg (fun x => some (pair.1,x)) (named f pair.2)
        · rfl

theorem take (loan : Loan) : loan.take (roots f ctx) ws = (loan.take ctx ws).map (Prod.map (descriptor f) id) := by
  cases h : ctx loan.name <;> simp [Loan.take,roots,h]
  rename_i b
  by_cases window : loan.window
  · rcases ws with _|⟨lo,_|⟨hi,tail⟩⟩ <;> simp [window]
    split
    · rfl
    · cases b.slice lo.toNat (hi.toNat-lo.toNat) <;> rfl
  · simp [window,Prod.map]

theorem supply (fs : Formals) :
    fs.supply (roots f ctx) ls ws = (fs.supply ctx ls ws).map (List.map (actual f)) := by
  induction fs generalizing ls ws with
  | nil => cases ls <;> cases ws <;> rfl
  | cons param fs ih =>
    cases param with
    | word =>
      cases ws with
      | nil => rfl
      | cons w ws => simp only [Formals.supply,ih]; cases Formals.supply ctx fs ls ws <;> rfl
    | view n ty =>
      cases ls with
      | nil => rfl
      | cons loan ls =>
        simp only [Formals.supply,take]
        cases h : loan.take ctx ws with
        | none => rfl
        | some pair =>
          obtain ⟨v,rest⟩ := pair
          simp [Prod.map,medium,ih]
          split
          · cases Formals.supply ctx fs ls rest <;> rfl
          · rfl

end ViveProofs.Scheduling.Lexical.Host.Relocation
