-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Storage
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings

/-! Read issued restrictions for a type tuple or an open call. -/
namespace Vive.Core

/-- Which open calls can change their effect when their types select another body. -/
structure OpenCallEffects where
  methods : Std.HashMap String ProcedureBindings
  intrinsic : Std.HashSet String
  dependent : Std.HashSet String

structure CallRestrictions where
  blocked : Std.HashSet String
  instances : List (ProcInstance × Bool) := []
  selected : Std.HashMap ProcInstance Bool := .ofList instances
  nativeTypes : CallPolicy.Storage.Index := {}
  /-- Distinguish intrinsic restrictions from those depending on a selected method. -/
  openEffects : Option OpenCallEffects := none
  /-- Bodies whose resource transfer has no type-dependent calls or events. -/
  plainTransfer : Thunk (String → Bool) := Thunk.pure (fun _ => false)

def CallRestrictions.contains (r : CallRestrictions) (name : String) (types : List Ty) : Bool :=
  r.selected.getD ⟨name, types⟩ (r.blocked.contains name)

abbrev CallRestrictions.external (effects : CallRestrictions) := effects.nativeTypes.external

/-- Conditional permission is an obligation on the selected implementation. -/
inductive EffectVerdict where
  | safe | excluded | conditional
  deriving BEq, Inhabited

def CallRestrictions.bodyEffect (r : CallRestrictions) (f : OpenCallEffects) (name : String) (types : List Ty) : EffectVerdict :=
  match r.selected[ProcInstance.mk name types]? with
  | some result => if result then .excluded else .safe
  | none =>
    if f.intrinsic.contains name then .excluded
    else if f.dependent.contains name then .conditional
    else if r.blocked.contains name then .excluded else .safe

def CallRestrictions.callEffect (r : CallRestrictions) (name : String) (types : List Ty) : EffectVerdict := Id.run do
  let some f := r.openEffects | return if r.contains name types then .excluded else .safe
  if let some b := f.methods[name]? then
    match b.choose types ProcedureBindings.fixedReceiver? with
    | .exact target => return r.bodyEffect f target []
    | .forward worker =>
      let some target := worker.fixedWorker? f.methods[worker.name]? | return .conditional
      return r.bodyEffect f target.name target.types
    | .missing => return .conditional
    | .original => if b.mayOverride types then return .conditional
  return r.bodyEffect f name types

end Vive.Core
