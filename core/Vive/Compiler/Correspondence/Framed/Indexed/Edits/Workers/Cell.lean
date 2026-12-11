-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Template
import Vive.Core.Reference.FrameOccupancy.Dense

/-! A cell changes storage type while its item is out.
    Both ordinary exits must refill the cell before narrowing it. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter (Payload)
open Adapter.Structured (live)

private theorem full (shape : Storage .single v) (hit : cell? v i = some item) :
    v = .buffer 1 #[item] ∧ set v i new = .buffer 1 #[new] := by
  cases shape with
  | @single value =>
    change #[value][i]? = some item at hit
    have zero := (Array.getElem?_eq_some_iff.mp hit).1
    change i < 1 at zero
    have : i = 0 := by omega
    subst i
    cases hit; exact ⟨rfl,rfl⟩

private theorem resident {r : Access} (h : r.Describes x) (kind : r.mode = .single) (hit : r.result = some t) :
    r.src.value x.env = .buffer 1 #[t.old.value x.env] ∧ r.hole.value x.env = .buffer 1 #[] ∧
      t.next.value x.env = .buffer 1 #[t.item.value x.env] := by
  obtain ⟨shape,get⟩ := h
  rw [kind] at shape
  simp only [hit] at get
  obtain ⟨before,after⟩ := full (new:=t.item.value x.env) shape (Mode.resident get.1)
  exact ⟨before,by rw [Access.vacancy,before]; rfl,get.2.symm.trans after⟩

def Case.single (b : Case) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect b.world op s m) :=
  b.using? .single fun r kind h =>
  match hit : r.result with
  | none => none
  | some t =>
    match op with
    | .cellStorage d src narrow =>
      let target := if narrow then t.next else r.src
      if have_ : s.slot src = some target then
        some ⟨true,(s.set! src .vacant).set! d target.symbol,m,fun x => by
          obtain ⟨before,_,after⟩ := resident (h x) kind hit
          have slot := live x.val.env have_
          dsimp only [Case.world,Adapter.World.structured,Case.env]
          simp only [Adapter.Env.put,Payload.render]
          cases narrow <;> simp only [target,Bool.false_eq_true,↓reduceIte,before,after] at slot ⊢
          all_goals rw [FrameOccupancy.Composition.cellStorage_effect slot]; rfl⟩
      else none
    | .take src d =>
      if have_ : s.slot src = some r.src then
        some ⟨true,(s.set! src r.hole.symbol).set! d t.old.symbol,m,fun x => by
          obtain ⟨before,hole,_⟩ := resident (h x) kind hit
          have slot := live x.val.env have_
          rw [before] at slot
          dsimp only [Case.world,Adapter.World.structured,Case.env]
          rw [take_buffer slot,Adapter.Env.put,Adapter.Env.put]
          simp only [Payload.render,hole]
          rfl⟩
      else none
    | .put d src =>
      if have_ : s.slot d = some r.hole ∧ s.slot src = some t.item then
        some ⟨true,(s.set! src .vacant).set! d t.next.symbol,m,fun x => by
          obtain ⟨_,hole,after⟩ := resident (h x) kind hit
          have slot := live x.val.env have_.1
          rw [hole] at slot
          dsimp only [Case.world,Adapter.World.structured,Case.env]
          rw [put_at slot (live x.val.env have_.2),Adapter.Env.put,Adapter.Env.put]
          simp only [Payload.render,after]
          rfl⟩
      else none
    | _ => none

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
