-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Source
import Vive.C.Compaction.Drain.Reader
import Vive.Core.Native.Resources.Source
import Vive.C.Resources.Callee
import Vive.Core.Native.Lowering

/-! Bind issued C profiles to the native names of the selected Core
types. Exchange and release plans are checked against the typedefs
and destructor bodies in this product. -/
namespace Vive.Compiler.Rendered.Compaction.Drain
open Core
open C.Compaction (Worker Lookup)
open C.Compaction.Rearrange (Exchange)
open C.Resources (Registry)

abbrev NativeTypes := C.Compaction.Drain.Types

def Types.native (t : Types) (l : Native.Lowering) : NativeTypes :=
  let ty := l.layout.ctype
  ⟨⟨ty t.element,t.record.elim "" ty,(l.layout.hostBinding t.element).isSome⟩,
    t.record.elim "" (fun r => ty (.ref r)),ty (.ref (.compact t.element))⟩

def Declarations (decls : List String) (t : NativeTypes) (k : Kind) :=
  (k.range = true ∨ C.Compaction.Drain.Layout decls t) ∧
    (k = .count ∨ k = .view → C.Compaction.Drain.References decls t)

instance : Decidable (Declarations ds t k) := by unfold Declarations; infer_instance

structure Moves (r : Registry) (t : NativeTypes) (cert : Exchange → Type) where
  shape : Exchange
  element : shape.element = t.cursor.element
  complete : shape.Complete r.types
  body : cert shape

def Moves.read? (r : Registry) (t : NativeTypes) {cert : Exchange → Type} (read : (e : Exchange) → Option (cert e)) :
    Option (Moves r t cert) := do
  let e ← C.Compaction.Rearrange.exchange? r.types t.cursor.element
  return ⟨e.val,e.property.1,e.property.2,← read e.val⟩

structure Releases (r : Registry) (l : Native.Lowering) (elem : Ty) where
  callee : C.Resources.Callee
  shape : C.Resources.Shape
  name : callee.cType = l.layout.ctype elem
  logical : Native.Resources.describe l.graph.records l.layout l.layout.types.length elem = some shape
  physical : r.types.fits shape callee.cType
  effect : callee.plan r = some shape.plan

private def destructor (w : Worker) :=
  match w.fetch "L1" with | some (.test (.destroy name _) ..) => some name | _ => none

def Releases.read? (r : Registry) (l : Native.Lowering) (elem : Ty) (w : Worker) : Option (Releases r l elem) :=
  let c := C.Resources.Callee.mk (l.layout.ctype elem) (destructor w)
  match h : Native.Resources.describe l.graph.records l.layout l.layout.types.length elem with
  | none => none
  | some shape =>
    if ok : r.types.fits shape c.cType ∧ c.plan r = some shape.plan then some ⟨c,shape,rfl,h,ok.1,ok.2⟩ else none

structure Cleanup (r : Registry) (l : Native.Lowering) (t : Types) (lookup : Lookup) (w : Worker) where
  release : Releases r l t.element
  body : C.Compaction.Drain.Closes lookup w (t.native l) release.callee.symbol

structure Finalizer (r : Registry) (l : Native.Lowering) (t : Types) (lookup : Lookup) (w : Worker) where
  release : Releases r l t.element
  backing : Releases r l (.buf t.element)
  symbol : String
  named : backing.callee.symbol = some symbol
  body : C.Compaction.Drain.Discards lookup w (t.native l) release.callee.symbol symbol

def Target (r : Registry) (l : Native.Lowering) (t : Types) (lookup : Lookup) (w : Worker) (k : Kind) (ordered := false) : Type := match k with
  | .reverse => Moves r (t.native l) (fun e => PLift (C.Compaction.Rearrange.Reverses w e ordered))
  | .rotate => Moves r (t.native l) (C.Compaction.Rearrange.Rotation lookup w)
  | .begin_ => Moves r (t.native l) (C.Compaction.Drain.Begins lookup w (t.native l))
  | .pop b => PLift (C.Compaction.Into.Form w (t.native l).cursor (.take b))
  | .count => PLift (C.Compaction.Into.Form w (t.native l).cursor (.count (t.native l).wrapperRef (t.native l).cursorRef))
  | .view => PLift (C.Compaction.Into.Form w (t.native l).cursor (.view (t.native l).wrapperRef (t.native l).cursorRef))
  | .finish => PLift (C.Compaction.Form w (C.Compaction.Drain.finish (t.native l)))
  | .close => Cleanup r l t lookup w
  | .discard => Finalizer r l t lookup w

def inspect? (r : Registry) (l : Native.Lowering) (t : Types) (lookup : Lookup) (w : Worker) (k : Kind) (ordered := false) :
    Option (Target r l t lookup w k ordered) :=
  let u := t.native l
  match k with
  | .reverse => Moves.read? r u fun e => (C.Compaction.Rearrange.reverse e ordered).certify w
  | .rotate => Moves.read? r u (C.Compaction.Rearrange.rotation? lookup w)
  | .begin_ => Moves.read? r u (C.Compaction.Drain.begins? lookup w u)
  | .pop b => C.Compaction.Into.certify w u.cursor (.take b)
  | .count => C.Compaction.Into.certify w u.cursor (.count u.wrapperRef u.cursorRef)
  | .view => C.Compaction.Into.certify w u.cursor (.view u.wrapperRef u.cursorRef)
  | .finish => (C.Compaction.Drain.finish u).certify w
  | .close => do
    let release ← Releases.read? r l t.element w
    return ⟨release,← C.Compaction.Drain.closes? lookup w u release.callee.symbol⟩
  | .discard => do
    let child ← C.Compaction.Child.find lookup w "L0"
    let release ← Releases.read? r l t.element child.worker
    let backing ← Releases.read? r l (.buf t.element) w
    match h : backing.callee.symbol with
    | none => none
    | some name => do
      let form ← (C.Compaction.Drain.discardAll u child.worker.name name).certify w
      let close ← C.Compaction.Drain.closes? lookup child.worker u release.callee.symbol
      return ⟨release,backing,name,h,child,form.down,close⟩

end Vive.Compiler.Rendered.Compaction.Drain
