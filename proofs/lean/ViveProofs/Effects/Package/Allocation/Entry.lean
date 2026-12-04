-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Payload

/-! Parameter checks begin at prefix sums of the declared
    carrier widths. Their conjunction checks each parameter at
    its physical position in the frame. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package.Plan (Arguments argument arguments)
open Vive.Surface.Layout (carrierCount)
open Vive.Surface.Package (ranges)
open Vive.Compiler.Package (WordContract)
open ViveProofs.Surface.Layout.Contracts (Checked Values carrier_bounds checks_iff)
open ViveProofs.Surface.Layout.Representation (CompleteSource)
open ViveProofs.Packages.Refinements (Representable)

def layoutTypes (ty : FunctionType) := (params ty).toList.map (·.1.1.2)

theorem layout_types {ty : FunctionType} (h : ty.params.size = ty.modes.size) :
    layoutTypes ty = ty.params.toList.map Prod.snd := by
  have bound : ty.params.zipIdx.toList.length ≤ ty.modes.toList.length := by simp [h]
  have same := List.map_fst_zip bound
  have eq := congrArg (List.map (fun x : (String × Ty) × Nat => x.1.2)) same
  unfold layoutTypes params
  rw [Array.toList_zip]
  have proj (xs : List (String × Ty)) (i : Nat) :
      (xs.zipIdx i).map (fun a => a.1.2) = xs.map Prod.snd := by
    induction xs generalizing i with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simpa [List.map_map,Function.comp_def,proj] using eq

def endpoint (e : TypeEnv) (i : Nat) : List Ty → Nat
  | [] => i
  | t :: ts => endpoint e (i+carrierCount e t) ts

theorem endpoint_le (ts) : i ≤ endpoint e i ts := by
  induction ts generalizing i with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_add_right ..) ih

def entries (e : TypeEnv) (i : Nat) : List Ty → List WordContract
  | [] => []
  | t :: ts => (ranges e t i "entry").toList ++ entries e (i+carrierCount e t) ts

def InputsHold (e : TypeEnv) (v : Values) (i : Nat) : List Ty → Prop
  | [] => True
  | t :: ts => Checked e v t i ∧ InputsHold e v (i+carrierCount e t) ts

theorem entries_iff (c : CompleteSource e) (ts) :
    (entries e start ts).all (·.accepts v) ↔ InputsHold e v start ts := by
  induction ts generalizing start with
  | nil => simp [entries,InputsHold]
  | cons t ts ih =>
    rw [entries,InputsHold,List.all_append,Bool.and_eq_true,ih,←checks_iff c.certified (edge := "entry")]
    simp only [List.all_eq_true,Array.mem_toList,Array.all_eq_true_iff_forall_mem]

theorem located_word (c : CompleteSource e) (m : r ∈ ranges e t i edge) (before : i+carrierCount e t ≤ s.formals.size) :
    ValidWord s edge r := by
  obtain ⟨edge_,_,upper,rep,prior⟩ := carrier_bounds c m
  have valid := Nat.lt_of_lt_of_le upper before
  exact ⟨edge_,rep,valid,fun g hit => Nat.lt_trans (prior.prior _ hit) valid⟩

theorem entry_valid (c : CompleteSource e) (ts) (mem : r ∈ entries e i ts) (before : endpoint e i ts ≤ s.formals.size) :
    ValidWord s "entry" r := by
  induction ts generalizing i with
  | nil => cases mem
  | cons _ _ ih =>
    rcases List.mem_append.mp mem with first|rest
    · exact located_word c (Array.mem_toList.mp first) (Nat.le_trans (endpoint_le _) before)
    · exact ih rest before

private theorem param_rows (e ty loans a x) :
    (argument e ty loans a x).contracts = a.contracts ++ ranges e x.1.1.2 a.slots.formals.size "entry" := by
  obtain ⟨⟨⟨_,_⟩,_⟩,_⟩ := x
  rfl

private theorem argument_loop (a : Arguments) (ps : List Param) :
    let ts := ps.map (·.1.1.2)
    let next := ps.foldl (argument e ty loans) a
    next.slots.formals.size = endpoint e a.slots.formals.size ts ∧
      next.contracts.toList = a.contracts.toList ++ entries e a.slots.formals.size ts := by
  induction ps generalizing a with
  | nil => simp [endpoint,entries]
  | cons p ps ih =>
    obtain ⟨g,sz,slots,_⟩ := argument_group e ty loans a p
    obtain ⟨width,rows⟩ := ih (argument e ty loans a p)
    rw [slots,sz.count] at width rows
    rw [param_rows,Array.toList_append,List.append_assoc] at rows
    exact ⟨width,rows⟩

theorem argument_rows (e ty name) :
    let a := arguments e ty name
    a.slots.formals.size = endpoint e 0 (layoutTypes ty) ∧
    a.contracts.toList = entries e 0 (layoutTypes ty) := by
  unfold arguments
  dsimp only
  rw [←Array.foldl_toList]
  exact argument_loop (e := e) (ty := ty) (loans := e.residentInputs.getD name #[])
    {slots := reserve ty.params} (params ty).toList

end ViveProofs.Effects.Package.Allocation
