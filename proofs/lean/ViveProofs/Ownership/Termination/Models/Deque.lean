-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Mutable
import ViveProofs.Libraries.Authored.Catalog.Deque

/-!
# Normalization and preserved role profiles of word deque operations

The representation is an ordered ring with valid length,
capacity and head. Reservation and edits establish the
invariant on both exits, including an allocation refusal.
Incoming roles are checked against the independent catalog
and its actual raw supplier definitions.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordDeque
open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Rings

def receiver : Receiver Request := ⟨.ring,fun v a b p m => ⟨v.val,v.property,a,b,p,m⟩⟩

namespace Create

def layout := ViveProofs.Libraries.Authored.Catalog.packed [none,some 0] 1
def io : Interface := ⟨[.vacant,.word],fun b => if b then [.ring] else []⟩

private theorem post (r : Init.Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Init.Request.spec r).ok) data)
      (layout.spec Init.Request.spec r).out := by
  simp only [Layout.spec,Function.comp_apply,Init.Request.spec,Init.output]
  cases h : r.result with
  | none => exact ⟨(),rfl⟩
  | some ring => exact ⟨(⟨ring,(Init.Request.success h).2.1⟩,()),rfl⟩

private theorem covered : Covered io (layout.spec Init.Request.spec) := by
  rintro ⟨_,cap,_⟩ policy mem
  exact ⟨⟨cap,policy,mem⟩,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io (spec := layout.spec Init.Request.spec) ViveProofs.Libraries.Authored.Catalog.Deque.init.read? covered
end Create

def reserve (op : Reserve.Operation) : Entry :=
  mutation receiver .one false (spec := op.spec true) (fun g q => Reserve.worker? g q op)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩)
    (fun r => ⟨⟨(op.result r).deq,(Reserve.preserves r op.exactly).valid⟩,rfl⟩)

def pop (side : Side) : Entry :=
  let op : Pop.Operation := ⟨.deque,side⟩
  mutation receiver .zero true (spec := op.spec true) (fun g q => Pop.raw? g q op)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (fun r => ⟨⟨op.updated r,op.valid r⟩,rfl⟩)

def width : Insert.Operation → Nat | .insert => 3 | .push _ => 2

private theorem inserted (op : Insert.Operation) (r : Request) : (op.result r).deq.Valid := by
  cases ok : (op.result r).ok with
  | true => exact (op.added r ok).2.1
  | false => rw [(op.denied r ok).1]; exact r.valid

def push (op : Insert.Operation) : Entry :=
  let l := scalar (width op) false [width op - 1]
  mutation receiver op.arity false (spec := l.spec op.spec) (fun g q => (Insert.cases_ g op).project? l q)
    (by intro _ _ _ _ _; cases op <;> exact ⟨rfl,rfl,rfl⟩)
    (retaining (by cases op <;> exact ⟨rfl,rfl⟩) (fun r => ⟨(op.result r).deq,inserted op r⟩) (by intro r; cases op <;> rfl))

def remove : Entry :=
  let l := scalar 2 true
  mutation receiver .one true (spec := l.spec Remove.spec) ViveProofs.Libraries.Authored.Catalog.Deque.remove.read?
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩)
    (retaining ⟨rfl,rfl⟩ (fun r => ⟨Remove.result r,(Remove.valid r).1⟩) (fun _ => rfl))

def swap (op : Swap.Operation) : Entry :=
  let l := if op = .swap then scalar 3 else scalar 2 true
  mutation receiver op.arity (decide (op ≠ .swap)) (spec := l.spec op.spec) (fun g q => (Swap.cases_ g op).project? l q)
    (by intro _ _ _ _ _; cases op <;> exact ⟨rfl,rfl,rfl⟩)
    (retaining (by cases op <;> exact ⟨rfl,rfl⟩) (fun r => ⟨op.output r,(op.valid r).1⟩) (by intro r; cases op <;> rfl))

def rotate (op : Rotate.Operation) : Entry :=
  let l := scalar 2
  mutation receiver .one false (spec := l.spec op.spec) (fun g q => (Rotate.Public.cases_ g op).project? l q)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩)
    (retaining ⟨rfl,rfl⟩ (fun r => ⟨op.result r,(op.properties r).1⟩) (fun _ => rfl))

def clear : Entry :=
  let op := Resize.Operation.clear
  let l := scalar 1
  mutation receiver .zero false (spec := l.spec op.spec) ViveProofs.Libraries.Authored.Catalog.Deque.clear.read?
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩)
    (retaining ⟨rfl,rfl⟩ (fun r => ⟨(op.result r).deq,(op.properties r).1⟩) (fun _ => rfl))

def resize (k : Resize.Kind) : Entry :=
  mutation receiver (if k = .cut then .one else .two) false (spec := k.raw) (fun g q => Resize.raw? g q k)
    (by intro _ _ _ _ _; cases k <;> exact ⟨rfl,rfl,rfl⟩)
    (by
      intro r
      cases k
      · exact ⟨⟨_,(Resize.Operation.truncate.properties r).1⟩,rfl⟩
      · exact ⟨⟨_,(Resize.Operation.resize.properties r).1⟩,rfl⟩)

def contiguous : Entry :=
  let l := scalar 1
  mutation receiver .zero false (spec := l.spec Contiguous.spec) ViveProofs.Libraries.Authored.Catalog.Deque.contiguous.read?
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩)
    (retaining ⟨rfl,rfl⟩ (fun r => ⟨_,(Contiguous.contiguous r.valid).1⟩) (fun _ => rfl))

def entries := [Create.entry,clear,resize .cut,resize .resize,contiguous,reserve .reserve,reserve .exact,pop .front,pop .back,remove,rotate .left,rotate .right] ++
  Insert.Operation.all.map push ++ Swap.Operation.all.map swap

end Rings

end ViveProofs.Ownership.Termination.Models
