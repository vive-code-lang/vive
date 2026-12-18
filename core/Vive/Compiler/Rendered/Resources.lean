-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Registry
import Vive.Core.Native.Resources.Aligned.Certificate
import Vive.Core.Native.Resources.Threaded.Certificate
import Vive.Core.Native.Lowering

/-! Read a resource typedef and its destructor from an issued
translation unit, by the names assigned to the selected type
in the callable's native layout. -/
namespace Vive.Compiler.Rendered.Resources

open Core
open C.Resources (Shape Registry)

abbrev Law := Registry → Native.Lowering → Ty → Type

abbrev ordinary : Law := fun r l => Native.Resources.Checked r l.graph.records l.layout
abbrev recursive : Law := fun r l => Native.Resources.Threaded.Checked r l.graph.records l.layout
abbrev objects (p : C.Resources.Aligned.Profile) : Law := fun r l => Native.Resources.Aligned.Checked p r l.graph.records l.layout
abbrev runs : Law := fun r l ty => Native.Resources.Checked r l.graph.records l.layout ty C.Resources.Runs.resolve
abbrev Reader (test : Law) (r : Registry) (l : Native.Lowering) := (ty : Ty) → Option (test r l ty)

def sparse (r : Registry) (l : Native.Lowering) : Reader runs r l :=
  Native.Resources.checkWith C.Resources.Runs.resolve r l.graph.records l.layout

def aligned (p : C.Resources.Aligned.Profile) (r : Registry) (l : Native.Lowering) : Reader (objects p) r l :=
  Native.Resources.Aligned.check p r l.graph.records l.layout

def direct (r : Registry) (l : Native.Lowering) : Reader ordinary r l := Native.Resources.check r l.graph.records l.layout

@[macro_inline] def threaded (r : Registry) (l : Native.Lowering) : Reader recursive r l :=
  let image := deferredIndex fun _ => Native.Resources.Threaded.read r l.graph.records l.layout
  fun t => image.get.bind fun im => Native.Resources.Threaded.check im t

structure Destructor (r : Registry) (l : Native.Lowering) (ty : Ty) (law : Law := ordinary) where
  selected : ty ∈ l.layout.types
  declaration : C.Resources.Origin
  parsed : r.types.origin (l.layout.ctype ty) = some declaration
  fn : C.Resources.Function
  location : C.Resources.Location
  found : r.find? (l.layout.dropName ty) = some (fn,location)
  checked : law r l ty

def inspectWith (resolve : Reader law r l) (ty : Ty) : Result (Destructor r l ty law) := do
  if h : ty ∈ l.layout.types then
    match form : r.types.origin (l.layout.ctype ty), drop_ : r.find? (l.layout.dropName ty) with
    | some def_,some (fn,at_) =>
      match resolve ty with
      | some ok => return ⟨h,def_,form,fn,at_,drop_,ok⟩
      | none => throw s!"mismatched release plan for {ty.spelling}"
    | _,_ => throw s!"missing C declaration or destructor for {ty.spelling}"
  else throw s!"type '{ty.spelling}' absent in the selected lowering"

def inspect (r : Registry) (l : Native.Lowering) (ty : Ty) := inspectWith (direct r l) ty

def selection (l : Native.Lowering) := l.layout.dropTypes l.graph

structure Attempt (r : Registry) (l : Native.Lowering) (law : Law := ordinary) where
  ty : Ty
  checked : Result (Destructor r l ty law)

def inspectAllWith (get : Reader law r l) : List (Attempt r l law) :=
  (selection l).map fun ty => ⟨ty,inspectWith get ty⟩

def inspectAll (r : Registry) (l : Native.Lowering) := inspectAllWith (direct r l)

theorem completeWith (get : Reader law r l) (done : (inspectAllWith get).all (·.checked.isOk))
    (member : ty ∈ selection l) : ∃ c, inspectWith get ty = .ok c := by
  have part : Attempt.mk ty (inspectWith get ty) ∈ inspectAllWith get := List.mem_map.mpr ⟨ty,member,rfl⟩
  have ok := List.all_eq_true.mp done _ part
  change (inspectWith get ty).isOk at ok
  cases h : inspectWith get ty with
  | ok d => exact ⟨d,rfl⟩
  | error e => rw [h] at ok; contradiction

theorem complete (done : (inspectAll r l).all (·.checked.isOk)) (member : ty ∈ selection l) :
    ∃ c, inspect r l ty = .ok c :=
  completeWith (direct r l) done member

end Vive.Compiler.Rendered.Resources
