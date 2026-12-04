-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Resources
import Vive.Core.Native.Resources.Sites.Selection

/-! Resolve the exact finalizer for the receiver type of a selected
drop. A primitive owner uses the runtime directly. Named methods
retain their declaration, symbol, location and typed body proof. -/
namespace Vive.Compiler.Rendered.Releases

open Core
open C.Resources (Registry)
open Resources (Destructor)
open Native.Resources.Sites (expected)

inductive Body (r : Registry) (l : Native.Lowering) (t : Ty) where
  | plain (d : Destructor r l t)
  | walker (d : Destructor r l t Resources.recursive)
  | object (p : C.Resources.Aligned.Profile) (d : Destructor r l t (Resources.objects p))
  | mask (d : Destructor r l t Resources.runs)

inductive Method (r : Registry) (l : Native.Lowering) : Ty → Type where
  | owner (alias : l.layout.ctype .owner = "vv_owner") : Method r l .owner
  | named (ty : t ≠ .owner) (body : Body r l t) : Method r l t

theorem target (h : t ≠ Ty.owner) : expected layout t = layout.dropName t := by
  cases t <;> first | contradiction | rfl

def Body.issued (d : Body r l t) : ∃ fn loc, r.find? (l.layout.dropName t) = some (fn,loc) := by
  cases d with
  | plain h | walker h | object _ h | mask h => exact ⟨_,_,h.found⟩

abbrev Reader (r : Registry) (l : Native.Lowering) := (ty : Ty) → Result (Method r l ty)

def resolve (r : Registry) (l : Native.Lowering) : Reader r l :=
  let walker := Thunk.mk fun _ => Resources.threaded r l
  let objects := Thunk.mk fun _ => C.Resources.Aligned.profiles r
  fun ty => do
    if h : ty = .owner then
      if ok : l.layout.ctype .owner = "vv_owner" then return h.symm ▸ .owner ok
      throw "expected a vv_owner descriptor"
    else
      match Resources.inspect r l ty with
      | .ok x => return .named h (.plain x)
      | .error reason =>
        if let .ok d := Resources.inspectWith walker.get ty then return .named h (.walker d)
        if let .ok d := Resources.inspectWith (Resources.sparse r l) ty then return .named h (.mask d)
        for p in objects.get do
          if let .ok d := Resources.inspectWith (Resources.aligned p r l) ty then return .named h (.object p d)
        throw reason

end Vive.Compiler.Rendered.Releases
