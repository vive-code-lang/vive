-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Order
import ViveProofs.Libraries.Resident.Cached.Worker.Main
import ViveProofs.Libraries.Resident.Capture

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (mode : Bool) where
  item : Ty
  policy : Ty
  key : Ty
  params : q.decl.args.map (·.ty) = [.buf item,.word,.word,.ref policy]
  projection : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering key projection
  impl : Worker.Layout p q projection mode
  method_ : impl.collect.method_.proc.decl.args.map (·.ty) = [.ref policy,.ref item,key]

private def keyType (p : Checked) (q : CheckedProc) : Option Ty := do
  let proj ← target p q 4
  let method_ ← target p proj.proc 4
  let k ← method_.proc.decl.args[2]?
  return k.ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (mode : Bool) : Option (Header rs p q mode) :=
  match args : (q.decl.args.map (·.ty) : List Ty) with
  | [.buf item,.word,.word,.ref policy] => do
    let key ← keyType p q
    let projection ← StructuralKeys.infer rs .ordering p.procs.length key
    let impl ← Worker.inspect p q projection.val mode
    if ok : impl.collect.method_.proc.decl.args.map (·.ty) = [.ref policy,.ref item,key] then
      return ⟨item,policy,key,args,projection.val,projection.property,impl,ok⟩
    none
  | _ => none

def name (mode : Bool) := if mode then "slice_sort_by_cached_key_with_settlement" else "slice_sort_by_cached_key"

def reader (mode : Bool) : Reader :=
  ⟨name mode,fun rs p q => Header rs p q mode,fun rs p q => inspect rs p q mode⟩

def family : Family := ⟨reader false,reader true⟩
abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

def Header.hooks (c : Header rs p q mode) (proj : KeySpec) (settle : SettleSpec) (good : Sound proj c.projection) : Hooks :=
  ⟨c.projection,proj,settle,good⟩

/-- The method relations describe the actual invocation, including
    memory changes that acquire or retire an owned key. -/
theorem Header.correct (c : Header rs p q mode) (w : Window) (proj : KeySpec) (settle : SettleSpec)
    (good : Sound proj c.projection) (valid : w.Valid w.initial)
    (project : Project.Instance p c.impl.collect.method_.proc pol w proj)
    (finish : c.impl.cleanup.resolves w.policy pol (c.hooks proj settle good)) :
    ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (w.childArgs w.initial)) m ok (w.childArgs ys) after ∧
      Outcome w (c.hooks proj settle good) mode pol m ok ys after :=
  Worker.run (hooks := c.hooks proj settle good) c.impl valid ⟨project,finish⟩

end ViveProofs.Libraries.Resident.Cached
