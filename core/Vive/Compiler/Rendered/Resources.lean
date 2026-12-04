-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Resources.Source
import Vive.Compiler.Rendered.Export

/-! Read a resource typedef and its destructor from an issued
translation unit, by the names assigned to the selected type
in the callable's native layout. -/
namespace Vive.Compiler.Rendered.Resources

open Core
open C.Resources (Shape Registry)

structure Destructor (r : Registry) (l : Native.Lowering) (ty : Ty) where
  selected : ty ∈ l.layout.types
  declaration : C.Resources.Layout
  parsed : r.types.lookup (l.layout.ctype ty) = some declaration
  fn : C.Resources.Function
  location : C.Resources.Location
  found : r.find? (l.layout.dropName ty) = some (fn,location)
  checked : Native.Resources.Checked r l.graph.records ty (l.layout.ctype ty) (l.layout.dropName ty)

def inspect (r : Registry) (l : Native.Lowering) (ty : Ty) : Result (Destructor r l ty) := do
  if h : ty ∈ l.layout.types then
    match form : r.types.lookup (l.layout.ctype ty), drop_ : r.find? (l.layout.dropName ty) with
    | some def_,some (fn,at_) =>
      match Native.Resources.check r l.graph.records ty (l.layout.ctype ty) (l.layout.dropName ty) with
      | some ok => return ⟨h,def_,form,fn,at_,drop_,ok⟩
      | none => throw s!"mismatched release plan for {ty.spelling}"
    | _,_ => throw s!"missing C declaration or destructor for {ty.spelling}"
  else throw s!"type '{ty.spelling}' absent in the selected lowering"

def selection (l : Native.Lowering) := l.layout.dropTypes l.graph

structure Attempt (r : Registry) (l : Native.Lowering) where
  ty : Ty
  checked : Result (Destructor r l ty)

def inspectAll (r : Registry) (l : Native.Lowering) : List (Attempt r l) :=
  (selection l).map fun ty => ⟨ty,inspect r l ty⟩

theorem complete (done : (inspectAll r l).all (·.checked.isOk)) (member : ty ∈ selection l) :
    ∃ c, inspect r l ty = .ok c := by
  have part : Attempt.mk ty (inspect r l ty) ∈ inspectAll r l := List.mem_map.mpr ⟨ty,member,rfl⟩
  have ok := List.all_eq_true.mp done _ part
  change (inspect r l ty).isOk at ok
  cases h : inspect r l ty with
  | ok d => exact ⟨d,rfl⟩
  | error e => rw [h] at ok; contradiction

end Vive.Compiler.Rendered.Resources
