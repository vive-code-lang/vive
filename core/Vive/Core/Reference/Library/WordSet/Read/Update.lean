-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Slots

/-! Check the load, two metadata stores and sparse take in
    the selected unlink procedure, including their precise
    order and the returned resident. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
variable {f : Frame}
private theorem cell (x : Input true) : idx x.val < x.val.t.cap := occupied x.val.valid (found_ x)
private theorem loc (x : Input true) : x.val.position.backed x.val.t.cap := inside x.val.valid (found_ x)
private theorem held (x : Input true) (h : f.object? i=some (.atom .dir)) :
    liveAt ((world true x).slots f) i=.ok x.val.t.dir.owner := (world true x).held h
private theorem load (x : Input true) (h : f.object? i=some (.atom .dir)) (a : f.number? p=some (.ref .addr)) :
    let e := world true x
    runOp policy (e.slots f) m (.load j i p)=.ok ⟨true,e.slots (f.set! j (reg .follow)),m⟩ := by
  have v := Directory.load (p := .link (idx x.val)) (j:=i) (k:=j) (m:=m) (policy:=policy)
    (.inl (held x h)) x.val.valid.fits (cell x) ((world true x).arg a)
  dsimp only; rw [v,Env.put]; rfl

private theorem detach (x : Input true) (h : f.object? i=some (.atom .dir))
    (a : f.number? p=some (.ref .ptr)) (b : f.number? q=some (.ref .follow)) :
    let e := world true x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .edit)),m⟩ := by
  have v := Directory.store (held x h) (m:=m) (policy:=policy) x.val.valid.fits (loc x) ((world true x).arg a) ((world true x).arg b)
  dsimp only; rw [v,Env.put]; rfl

private theorem prepend (x : Input true) (h : f.object? i=some (.atom .edit))
    (a : f.number? p=some (.ref .addr)) (b : f.number? q=some (.ref .free)) :
    let e := world true x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .done)),m⟩ := by
  let dir := unthread x.val.t x.val.key (idx x.val)
  have ready : liveAt ((world true x).slots f) i=.ok dir.owner := (world true x).held h
  have v := Directory.store (p := .link (idx x.val)) (m:=m) (policy:=policy)
    ready x.val.valid.fits (cell x) ((world true x).arg a) ((world true x).arg b)
  dsimp only; rw [v,Env.put]; rfl

private theorem take (x : Input true) (h : f.object? i=some (.atom .old)) (a : f.number? p=some (.ref .idx)) :
    let e := world true x
    runOp policy (e.slots f) m (.stake i p j)=.ok ⟨true,e.slots ((f.set! i (atom .taken)).set! j (reg .key)),m⟩ := by
  let t := x.val.t
  let n := idx x.val
  have row : WordDeque.Image.Holds ((world true x).slots f) i t.row := .inl ((world true x).held h)
  have addr : WordDeque.Image.Address ((world true x).slots f) p n := .ofWord ((world true x).arg a)
    (Nat.lt_trans (cell x) (cap_fit x.val.valid.fits))
  have ok : t.row.cell n=some x.val.key := by
    change t.slots[n]?.join=_
    have h : t.slots[n]?=some (some x.val.key) := hit x.val.valid (found_ x)
    rw [h]; rfl
  dsimp only; rw [row.take addr (cell x) ok,Env.put,Env.put]; rfl

def edit? (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world true) op f m) :=
  match op with
  | .load j i p =>
    if h : f.object? i=some (.atom .dir) ∧ f.number? p=some (.ref .addr) then
      some ⟨true,f.set! j (reg .follow),m,fun x => load x h.1 h.2⟩ else none
  | .store i p q =>
    if h : f.object? i=some (.atom .dir) ∧ f.number? p=some (.ref .ptr) ∧ f.number? q=some (.ref .follow) then
      some ⟨true,f.set! i (atom .edit),m,fun x => detach x h.1 h.2.1 h.2.2⟩
    else if h : f.object? i=some (.atom .edit) ∧ f.number? p=some (.ref .addr) ∧ f.number? q=some (.ref .free) then
      some ⟨true,f.set! i (atom .done),m,fun x => prepend x h.1 h.2.1 h.2.2⟩ else none
  | .stake i p j =>
    if h : f.object? i=some (.atom .old) ∧ f.number? p=some (.ref .idx) then
      some ⟨true,(f.set! i (atom .taken)).set! j (reg .key),m,fun x => take x h.1 h.2⟩ else none
  | _ => none

end Vive.Core.Reference.Library.WordSet.Read
