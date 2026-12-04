-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Branch
import ViveProofs.Effects.Package.Allocation.Entry

/-! The selected return convention determines the exact success
    and refusal checks. A resident loan uses its provider contract.
    Ordinary and split returns check their physical payloads. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package (ABI Member Interface memberName ranges)
open Vive.Surface.Package.Plan (ResultSlots Arguments)
open Vive.Surface.Layout (carrierCount)
open Vive.Compiler.Package (WordContract)
open ViveProofs.Surface.Layout.Contracts (Checked Values checks_iff)
open ViveProofs.Surface.Layout.Representation (CompleteSource)
inductive Outcome where
  | loan (role : String)
  | returned
  | split (yes no : Image)

def direction (ok : Bool) := if ok then "ok" else "err"

def Outcome.rows (e : TypeEnv) (t : Ty) (at_ : Nat) (ok : Bool) : Outcome → List WordContract
  | .loan _ => []
  | .returned => if ok then (ranges e t at_ "ok").toList else []
  | .split yes no => (if ok then yes else no).constraints e (direction ok)

def Outcome.check (e : TypeEnv) (t : Ty) (at_ : Nat) (v : Values) (ok : Bool) : Outcome → Prop
  | .loan _ => True
  | .returned => if ok then Checked e v t at_ else True
  | .split yes no =>
    let img := if ok then yes else no
    Holds e img.table img.args v

/-- Which return convention the shared declaration selects, plus
    placement facts about that convention in its final frame. -/
inductive Convention (e : TypeEnv) (symbol : String) (t : Ty) (xs : Array ExitDecl) (i : Nat) (slots : Slots) :
    Outcome → Prop
  | loan : e.residentProducers[symbol]? = some role → Convention e symbol t xs i slots (.loan role)
  | returned : e.residentProducers[symbol]? = none → xs.isEmpty → slots.formals.size = i+carrierCount e t →
      Convention e symbol t xs i slots .returned
  | split : e.residentProducers[symbol]? = none → ¬xs.isEmpty → Manifest e slots t xs yes no →
      Convention e symbol t xs i slots (.split yes no)

private theorem acquire_rows (ok : Package.Plan.acquire e a t sym site role = .ok result_) :
    result_.contracts = #[] := by
  unfold Package.Plan.acquire at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  rfl

def Projects (e : TypeEnv) (w : Wire) : Outcome → Prop
  | .split yes no => w = paired e yes no
  | _ => True

theorem result_layout (h : CompleteExits f.exits) (ok : Package.Plan.results e ty f sym site a = .ok r) :
    let i := a.slots.formals.size
    ∃ o : Outcome, Convention e sym ty.result f.exits i r.slots o ∧ Projects e (wire r) o ∧
      r.contracts.toList = o.rows e ty.result i true ++ o.rows e ty.result i false := by
  unfold Package.Plan.results at ok
  cases eq : e.residentProducers[sym]? <;> rw [eq] at ok
  next =>
    dsimp only at ok
    split at ok <;> rename_i empty
    · cases ok
      have w := (result a.slots (Layout.carriers e ty.result)).count
      have n : (Layout.carriers e ty.result).size = carrierCount e ty.result := by simp [Layout.carriers]
      rw [n] at w
      exact ⟨.returned,.returned eq empty w,True.intro,(List.append_nil _).symm⟩
    · obtain ⟨x,y,manifest,shape⟩ := split_layout h ok
      exact ⟨.split x y,.split eq empty manifest,shape,congrArg Wire.rows shape⟩
  next role => exact ⟨.loan role,.loan eq,True.intro,congrArg Array.toList (acquire_rows ok)⟩

theorem Convention.valid (h : Convention e sym ty xs i s o) (c : CompleteSource e) (b : Bool)
    (mem : r ∈ o.rows e ty i b) : ValidWord s (direction b) r := by
  cases h with
  | loan => cases mem
  | returned _ _ size =>
    cases b
    · cases mem
    · exact located_word c (Array.mem_toList.mp mem) (by omega)
  | split _ _ m =>
    cases b
    · exact m.err.placed.valid c mem
    · exact m.ok.placed.valid c mem

theorem Convention.accepts (h : Convention e sym ty xs i s o) (c : CompleteSource e) (b : Bool) :
    (o.rows e ty i b).all (·.accepts v) ↔ o.check e ty i v b := by
  cases h with
  | loan => exact iff_of_true rfl True.intro
  | returned =>
    cases b
    · exact iff_of_true rfl True.intro
    · simp [Outcome.rows,Outcome.check,←checks_iff c.certified (edge := "ok"),Array.all_eq_true_iff_forall_mem]
  | split _ _ m =>
    cases b
    · exact m.err.placed.accepts c
    · exact m.ok.placed.accepts c

end ViveProofs.Effects.Package.Allocation
