-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Deque

/-!
# Owning deque iteration and draining

Entering an iterator transfers a valid ring. Starting a
drain also checks the half-open interval. Its refusal
returns the original ring, and a premature finish returns
the live drain. Advancing either endpoint preserves the
cursor needed for the next read or disposal.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordDeque
open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Rings.Iteration

def take : Entry :=
  let l := ViveProofs.Libraries.Authored.Catalog.packed [some 0,none] 1
  fromCatalog ⟨[.ring,.vacant],fun ok => if ok then [.vacant,.ringIter] else [.ring]⟩ (spec := l.spec Into.Operation.construct.spec)
    (fun g q => (Into.cases_ g .construct).project? l q) (by
      rintro ⟨v,_,_⟩ p m
      exact ⟨⟨v.val,v.property,0,0,p,m⟩,rfl,rfl,rfl,((),v,()),rfl⟩)

def cursor : Receiver Request := ⟨.ringIter,fun v a b p m => ⟨v.val,v.property,a,b,p,m⟩⟩

def next (side : Side) : Entry :=
  let op : Pop.Operation := ⟨.iter,side⟩
  mutation cursor .zero true (spec := op.spec true) (fun g q => Pop.raw? g q op)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (fun r => ⟨⟨op.updated r,op.valid r⟩,rfl⟩)

def release : Entry :=
  fromCatalog ⟨[.ringIter],fun _ => []⟩ (spec := (scalar 1).spec Into.Operation.discard.spec)
    (fun g q => (Into.cases_ g .discard).project? (scalar 1) q) (by
      rintro ⟨v,_⟩ p m
      exact ⟨⟨v.val,v.property,0,0,p,m⟩,rfl,rfl,rfl,(),rfl⟩)

def length : Entry :=
  let l := scalar 1 true
  fromCatalog ⟨[.ringIter,.vacant],fun _ => [.ringIter,.word]⟩ (spec := l.spec Into.Operation.len.spec)
    (fun g q => (Into.cases_ g .len).project? l q) (by
      rintro ⟨v,_,_⟩ p m
      exact ⟨⟨v.val,v.property,0,0,p,m⟩,rfl,rfl,rfl,(v,v.val.len.toUInt64,()),rfl⟩)

def remaining : Entry :=
  let l := ViveProofs.Libraries.Authored.Catalog.Deque.remaining
  fromCatalog ⟨[.ringIter,.vacant],fun _ => [.vacant,.ring]⟩ (spec := l.spec Into.Operation.len.spec)
    (fun g q => (Into.cases_ g .len).project? l q) (by
      rintro ⟨v,_,_⟩ p m
      exact ⟨⟨v.val,v.property,0,0,p,m⟩,rfl,rfl,rfl,((),v,()),rfl⟩)

def entries := [take,next .front,next .back,length,release,remaining]

end Rings.Iteration

namespace Rings.Draining

def layout := ViveProofs.Libraries.Authored.Catalog.Deque.drainLayout

def io : Interface := ⟨[.ring,.word,.word,.vacant],fun ok => if ok then [.vacant,.word,.word,.ringDrain] else [.ring]⟩

private theorem post (r : Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Drain.start r).ok) data)
      (layout.spec Drain.start r).out := by
  simp only [Layout.spec,Function.comp_apply,Drain.start,Drain.startOut]
  by_cases h : Drain.permits r
  · rw [if_pos h]
    exact ⟨((),r.a,r.b,⟨_,Drain.valid h⟩,()),rfl⟩
  · rw [if_neg h]
    exact ⟨(⟨_,r.valid⟩,()),rfl⟩

def enter : Entry :=
  fromCatalog io (spec := layout.spec Drain.start) ViveProofs.Libraries.Authored.Catalog.Deque.drain.read? (by
    rintro ⟨v,a,b,_,_⟩ p m
    exact ⟨⟨v.val,v.property,a,b,p,m⟩,rfl,rfl,rfl,post _⟩)

def cursor : Receiver Drain.Context := ⟨.ringDrain,fun v _ _ p m => ⟨v.val,v.property,p,m⟩⟩

def next (side : Side) : Entry :=
  mutation cursor .zero true (spec := Drain.advanceRaw side) (fun g q => Drain.Read.next? g q side true)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (fun r => ⟨⟨_,r.valid.next side⟩,rfl⟩)

def exit : Interface := ⟨[.ringDrain,.vacant],fun ok => if ok then [.vacant,.ring] else [.ringDrain]⟩

private theorem finished (r : Drain.Context) :
    ∃ data, Library.Prefix (encoded (exit.post (Drain.Close.spec r).ok) data) (Drain.Close.spec r).out := by
  simp only [Drain.Close.spec,Drain.Close.result]
  by_cases h : r.d.active
  · have no : decide (¬r.d.active) = false := by simp [h]
    rw [no,if_pos h]
    exact ⟨(⟨_,r.valid⟩,()),rfl⟩
  · have yes : decide (¬r.d.active) = true := by simp [h]
    rw [yes,if_neg h]
    exact ⟨((),⟨_,r.valid.result.1⟩,()),rfl⟩

def finish := fromCatalog exit Drain.Close.raw? (by
  rintro ⟨v,_,_⟩ p m
  exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,finished _⟩)

def close := fromCatalog exit Drain.Dispose.closeAll? (by
  rintro ⟨v,_,_⟩ p m
  exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,((),⟨_,v.property.result.1⟩,()),rfl⟩)

def release : Entry :=
  fromCatalog ⟨[.ringDrain],fun _ => []⟩ (spec := (scalar 1).spec Drain.discard)
    ViveProofs.Libraries.Authored.Catalog.Deque.discard.read? (by
      rintro ⟨v,_⟩ p m
      exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,(),rfl⟩)

def entries := [enter,next .front,next .back,finish,close,release]

end Rings.Draining

end ViveProofs.Ownership.Termination.Models
