-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Reader
import ViveProofs.Surface.Frontend

namespace ViveProofs.Libraries.Resident.Family

structure Certificate (r : Family) (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  verified : ∀ q ∈ source.selected.graph.procs, Verified r source.input.records source.selected.graph q

def Certificate.workers (g : Certificate r files root) := g.source.selected.graph.procs.filter r.applies

def certify (r : Family) (files : Vive.Source.Files) (root : String) : Except String (Certificate r files root) := do
  let src ← Surface.certify files root
  let h ← check r src.input.records src.selected.graph
  return ⟨src,h.down⟩

end ViveProofs.Libraries.Resident.Family

namespace ViveProofs.Libraries.Resident.Ordered
open Vive.Core

/-- Both orderings receive the backing and its two bounds. The ordinary
    suffix is empty for sorting and contains the rank for selection. -/
structure Natural (q : CheckedProc) (extra : List Ty) (impl : Ty → Type) where
  ty : Ty
  params : q.decl.args.map (·.ty) = .buf ty :: .word :: .word :: extra
  implementation : impl ty

structure Supplied (q : CheckedProc) (extra : List Ty) (impl : Type) where
  ty : Ty
  policy : Ty
  params : q.decl.args.map (·.ty) = .buf ty :: .word :: .word :: .ref policy :: extra
  implementation : impl

def family (name : String) (extra : List Ty)
    {N : List Record → Checked → CheckedProc → Ty → Type} {P : Checked → CheckedProc → Type}
    (read : ∀ rs p q ty, Option (N rs p q ty)) (inspect : ∀ p q, Option (P p q)) : Family where
  ordinary := ⟨name, fun rs p q => Natural q extra (N rs p q), fun rs p q =>
    match h : (q.decl.args.map (·.ty) : List Ty) with
    | .buf ty :: .word :: .word :: rest =>
      if t : rest = extra then (read rs p q ty).map fun v => ⟨ty,t ▸ h,v⟩ else none
    | _ => none⟩
  supplied := ⟨name ++ "_by", fun _ p q => Supplied q extra (P p q), fun _ p q =>
    match h : (q.decl.args.map (·.ty) : List Ty) with
    | .buf ty :: .word :: .word :: .ref policy :: rest =>
      if t : rest = extra then (inspect p q).map fun v => ⟨ty,policy,t ▸ h,v⟩ else none
    | _ => none⟩

end ViveProofs.Libraries.Resident.Ordered
