-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Capacity

/-! A successful boxed conversion trims to the initialized length.
    Its shared view and the vector recovered from the same boxed
    owner have the original sequence, in order. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Boxed
open Reference Reference.Library Reference.Library.Collection
open Capacity (State Request)
variable {lib : Inventory files}

structure Family (lib : Inventory files) (ty : Ty) where
  box : Worker lib "vector_into_boxed_slice" [ty] Catalog.Capacity.box
  view : Worker lib "boxed_slice_view" [ty] Catalog.Capacity.borrowed
  release : Worker lib "boxed_slice_into_vec" [ty] Catalog.Capacity.recover
def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  let box ← Worker.read lib _ [ty] _
  let view ← Worker.read lib _ [ty] _
  let recover ← Worker.read lib _ [ty] _
  return ⟨box,view,recover⟩

def vector (r : Request .vector) := Value.buffer r.source.cap r.source.items
def shape (x : Value) := Value.record [x]
def next (r : Request .vector) : Request .vector :=
  {r with
    source:={r.source with cap:=r.source.len}
    valid:=⟨Nat.le_refl _,Nat.le_trans r.valid.1 r.valid.2⟩
    mem:=(Capacity.result r .box).mem}
def contents (r : Request .vector) := Value.slice r.source.items 0 r.source.len
def make (r : Request .vector) : Adapter.Call :=
  ⟨#[some (vector r),none],r.mem,r.policy,0,true,#[none,some (shape (vector (next r)))],(next r).mem⟩
def view (r : Request .vector) : Adapter.Call :=
  let owner := some (Value.reference (shape (vector r)))
  ⟨#[owner,none],r.mem,r.policy,0,true,#[owner,some (contents r)],r.mem⟩
def return_ (r : Request .vector) : Adapter.Call :=
  ⟨#[some (shape (vector r)),none],r.mem,r.policy,0,true,#[none,some (vector r)],r.mem⟩

variable (r : Request .vector)
private theorem reader : Catalog.Capacity.borrowed.spec r.input=view r := by
  open Capacity Laws in
  change boxedView.spec r.input=_
  have owner : value r.input (store cells)=vector r := by change Store.raw (r.input.store cells)=_; rw [load]; rfl
  have data : cells.view r.input=r.source.items.toSubarray := by unfold Source.view; rw [load]; rfl
  have hi : index r.input (count-0)=r.source.len := by rw [Laws.sub r.input (by simp)]; simp
  have yes_ : Question.test r.input (.range cells 0 (count-0)) := by
    simp [hi,data,Array.toSubarray,Subarray.size,State.len]
  have loan : value r.input (part cells 0 (count-0))=contents r := by
    simp [hi,descriptor,data,Array.toSubarray,contents]
  have ref : value r.input (tuple [store cells]).ref = .reference (shape (vector r)) := by rw [←owner]; rfl
  simp [boxedView,read,Sequence.openAt,Adapter.Diagram.eval,yes_,yes,loan,observed,fill,interpret,ref,view]
private theorem recover : Catalog.Capacity.recover.spec r.input=return_ r := by
  open Capacity in
  change (Handle.recover (Handle.bare cells)).spec r.input=_
  have owner : value r.input (store cells)=vector r := by change Store.raw (r.input.store cells)=_; rw [load]; rfl
  unfold return_; rw [←owner]; rfl
theorem Family.roundTrip (w : Family lib ty) (ok : (Capacity.result r .box).ok) :
    w.box.runs (make r) ∧ w.view.runs (Boxed.view (next r)) ∧ w.release.runs (return_ (next r)) := by
  have size := (Capacity.granted r ok).1.trans (Capacity.compact r)
  have out : Catalog.Capacity.box.spec r = make r := by
    change Capacity.spec .vector .box r=_
    unfold Capacity.spec; dsimp only; rw [ok,size]; rfl
  rw [←out,←reader,←recover]
  exact ⟨w.box.executes _,w.view.executes _,w.release.executes _⟩
end Boxed

end ViveProofs.Libraries.Authored
