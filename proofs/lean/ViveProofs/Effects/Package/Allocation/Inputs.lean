-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Groups
import Vive.Surface.Package.ABI.Plan

/-! The input groups concatenate to the formal names allocated
    in parameter order, with one group per parameter and mode. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package.Plan (Arguments arguments)

def flatten (gs : Array (Array String)) := gs.toList.flatMap Array.toList

def Listed (a : Arguments) := Allocated a.slots ∧ keys a.slots = flatten a.groups

theorem listed_start (ty : FunctionType) : Listed {slots := reserve ty.params} :=
  ⟨allocated _,rfl⟩

abbrev Param := ((String × Ty) × Nat) × ParamMode

/-- Apply the planner to one entry of the indexed parameter list. -/
abbrev argument (e : TypeEnv) (ty : FunctionType) (loans : Array ResidentInput) (args : Arguments) (p : Param) :=
  let ((param,i),mode) := p
  Vive.Surface.Package.Plan.argument e ty loans args i param mode

def inputName (p : Param) := p.1.1.1
def inputSize (e : TypeEnv) (p : Param) := Layout.carrierCount e p.1.1.2
def params (ty : FunctionType) := ty.params.zipIdx.zip ty.modes

theorem arguments_eq (e : TypeEnv) (ty : FunctionType) (name : String) :
    arguments e ty name = (params ty).toList.foldl (argument e ty (e.residentInputs.getD name #[]))
      {slots := reserve ty.params} := by
  rw [Array.foldl_toList]
  rfl

theorem argument_lanes (e ty loans a v) : ∃ carrier,
    let g := a.slots.group (inputName v) carrier (inputSize e v) true (Vive.Surface.Package.Plan.inputMode v.2 carrier)
    (argument e ty loans a v).slots = g.1 ∧ (argument e ty loans a v).groups = a.groups.push g.2 := by
  obtain ⟨⟨⟨n,t⟩,i⟩,mode⟩ := v
  let origin := (loans.find? (·.residentInput == i)).map (fun loan => ty.params[loan.parentInput]!.1)
  let carrier := (Layout.inputCarrier e t mode origin).1
  exact ⟨carrier,rfl,rfl⟩

theorem argument_group (e ty loans a v) : ∃ g, Sized a.slots g (inputSize e v) ∧
    (argument e ty loans a v).slots = g.1 ∧ (argument e ty loans a v).groups = a.groups.push g.2 := by
  obtain ⟨carrier,p,q⟩ := argument_lanes e ty loans a v
  exact ⟨_,group a.slots _ carrier _ _ _,p,q⟩

theorem listed_argument (ok : Listed a) : Listed (argument e ty loans a v) := by
  obtain ⟨g,sz,slots,gs⟩ := argument_group e ty loans a v
  unfold Listed
  rw [slots,gs]
  refine ⟨sz.added.valid ok.1,?_⟩
  rw [sz.added.names,ok.2]
  simp [flatten]

theorem listed_arguments (e ty name) : Listed (arguments e ty name) := by
  let f := argument e ty (e.residentInputs.getD name #[])
  have all (xs : List _) (a : Arguments) (known : Listed a) : Listed (xs.foldl f a) := by
    induction xs generalizing a with
    | nil => exact known
    | cons _ _ ih => exact ih _ (listed_argument known)
  rw [arguments_eq]
  exact all _ _ (listed_start ty)


end ViveProofs.Effects.Package.Allocation
