-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTuple

namespace Vive.Core

/-- A procedure name and type arguments. In an open requirement the
    arguments can still contain parameters from the caller's scope. -/
structure ProcInstance where
  name : String
  types : List Ty
  deriving BEq, Inhabited, Repr

def ProcInstance.spelling (i : ProcInstance) : String :=
  if i.types.isEmpty then i.name else
    i.name ++ "<" ++ String.intercalate "," (i.types.map Ty.spelling) ++ ">"

def ProcInstance.ofCall (name : String) (args : List Ty) (bindings : List (String × Ty)) : ProcInstance :=
  ⟨name, TypeBindings.substTuple args bindings⟩

theorem ProcInstance.ofCall_empty (name : String) (types : List Ty) :
    ofCall name types [] = ⟨name,types⟩ := by
  simp [ofCall,TypeBindings.substTuple,Ty.subst_empty]

def ProcInstance.subst (i : ProcInstance) (bindings : List (String × Ty)) : ProcInstance :=
  .ofCall i.name i.types bindings

def ProcInstance.atSites (sites : List (String × List Ty)) (bindings : List (String × Ty)) : List ProcInstance :=
  sites.map fun (name, args) => .ofCall name args bindings

instance : LawfulBEq ProcInstance where
  rfl := by
    rintro ⟨name,types⟩
    change (name == name && types == types) = true
    simp
  eq_of_beq := by
    rintro ⟨name,types⟩ ⟨other,args⟩ equal
    change (name == other && types == args) = true at equal
    have both : name = other ∧ types = args := by simpa using equal
    simp [both.1,both.2]

instance : DecidableEq ProcInstance := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq

instance : Hashable ProcInstance := ⟨fun inst => hash (inst.name,inst.types)⟩

end Vive.Core
