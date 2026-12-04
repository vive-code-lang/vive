-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Resources.Threaded.Source
import Vive.Core.CLayout.Recursive

/-! A typed release program for every entry and its return sites.
The certificate binds both the walker and the outer destructor
to the selected native layout and emitted declaration table. -/
namespace Vive.Core.Native.Resources.Threaded

open C.Resources (Registry Shape Family)
open C.Resources.Threaded (Program System prepare)

structure Image (r : Registry) (rs : List Record) (l : Layout) where
  program : C.Resources.Threaded.Program
  location : C.Resources.Location
  issued : r.findWalker? (RecursiveDrop.walkName l) = some (program,location)
  system : System
  built : C.Resources.Threaded.prepare program r = some system
  targets : List (Ty × Shape)
  declared : entries (program.active r) rs l system = some targets
  aligned : system.realizes (targets.map Prod.snd)
  closed : program.closed

def Image.family (im : Image r rs l) := im.system.family (im.targets.map Prod.snd)

def read (r : Registry) (rs : List Record) (l : Layout) : Option (Image r rs l) :=
  match hit : r.findWalker? (RecursiveDrop.walkName l) with
  | none => none
  | some (p,k) =>
    match built : C.Resources.Threaded.prepare p r with
    | none => none
    | some sys =>
      match declared : entries (p.active r) rs l sys with
      | none => none
      | some ts =>
        if ok : p.closed ∧ sys.realizes (ts.map Prod.snd) then
          some ⟨p,k,hit,sys,built,ts,declared,ok.2,ok.1⟩
        else none

structure Checked (r : Registry) (rs : List Record) (layout : Layout) (ty : Ty) where
  image : Image r rs layout
  shape : Shape
  declared : root (image.program.active r) rs layout ty = some shape
  physical : r.types.fits shape (layout.ctype ty)
  destructor : (image.program.active r).plan (layout.ctype ty) (layout.dropName ty) = some shape.plan

def check (im : Image r rs l) (ty : Ty) : Option (Checked r rs l ty) :=
  let active := im.program.active r
  match got : root active rs l ty with
  | none => none
  | some t =>
    if ok : r.types.fits t (l.ctype ty) ∧ active.plan (l.ctype ty) (l.dropName ty) = some t.plan then
      some ⟨im,t,got,ok.1,ok.2⟩
    else none

end Vive.Core.Native.Resources.Threaded
