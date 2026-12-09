-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Table

/-! A fixed array parks the last resident at the edited position.
    Editing the last element makes both exchanges decline. Their
    continuations agree, and the same prefix is restored. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
open Framed.Indexed.Edits.Workers (Storage)
variable {b : Case}

private theorem fixed (u : Given b) (k : b.kind = .array n) :
    u.x.owner = .array u.x.array ∧ u.x.array.length = n := by
  have eq := u.kind.trans k
  cases h : u.x.owner <;> simp [h,Container.kind] at eq
  simp [Input.array,h,eq]

theorem fixedGuard (u : Given b) (k : b.kind = .array limit.toNat) :
    decide (u.x.index < limit) = b.present := by
  obtain ⟨shape,len⟩ := u.fixed k
  rw [←u.hit,Input.read,shape]
  simp only [Container.load,UInt64.lt_iff_toNat_lt,←len]
  by_cases inside : u.x.index.toNat < u.x.array.length <;> simp [inside]

private theorem splitAt (u : Given b) (k : b.kind = .array n) (ok : b.present = true) :
    u.x.array = u.x.front ++ [u.x.last] ∧ u.x.array[u.x.index.toNat]? = some u.x.old := by
  obtain ⟨shape,_⟩ := u.fixed k
  have hit := u.active ok
  rw [Input.read,shape,Container.load] at hit
  have h : u.x.array ≠ [] := by intro nil; simp [nil] at hit
  exact ⟨by simpa [Input.front,Input.last,List.getLast?_eq_getLast h] using (List.dropLast_concat_getLast h).symm,hit⟩

theorem openFixed (slot : liveAt s src = .ok v) :
    runOp p s m (.object (.openPrefix dst src n)) = .ok ⟨true,(s.set! src none).set! dst (some v),m⟩ := by
  simp [runOp,objectOp,slot,bind,Except.bind,pure,Except.pure]

theorem popFixed (u : Given b) (k : b.kind = .array n) (ok : b.present = true)
    (slot : liveAt s src = .ok u.x.owner.value) :
    runOp p s m (.object (.popPrefix src dst)) =
      .ok ⟨true,(s.set! src (some (.record u.x.front))).set! dst (some u.x.last),m⟩ := by
  rw [(u.fixed k).1,Container.value,(u.splitAt k ok).1] at slot
  simp [runOp,objectOp,slot,bind,Except.bind,pure,Except.pure,List.dropLast_append_of_ne_nil]

theorem closeFixed (u : Given b) (k : b.kind = .array n)
    (slot : liveAt s src = .ok (u.y.owner u.x)) :
    runOp p s m (.object (.closePrefix dst src n)) =
      .ok ⟨true,(s.set! src none).set! dst (some (u.y.owner u.x)),m⟩ := by
  obtain ⟨shape,len⟩ := u.fixed k
  simp [runOp,objectOp,slot,bind,Except.bind,pure,Except.pure,Answer.owner,shape,Container.put,len]

theorem pushFixed (u : Given b) (k : b.kind = .array n) (ok : b.present = true)
    (slot : liveAt s dst = .ok (u.env.object .restored)) (item : liveAt s src = .ok (u.env.object .tail)) :
    runOp p s m (.object (.pushPrefix dst src n)) =
      .ok ⟨true,(s.set! src none).set! dst (some (u.y.owner u.x)),m⟩ := by
  obtain ⟨shape,len⟩ := u.fixed k
  obtain ⟨xs,hit⟩ := u.splitAt k ok
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have room : u.x.front.length + 1 = n := by simpa [xs] using len
  have small : ¬u.x.front.length ≥ n := by omega
  simp only [env,object] at slot item
  simp only [runOp,objectOp,slot,bind,Except.bind,List.length_set,small,↓reduceIte,item,pure,Except.pure,Answer.owner,shape,Container.put,xs,List.set_append]
  split <;> rename_i inside
  · rfl
  · have eq : u.x.index.toNat = u.x.front.length := by omega
    simp [eq,List.set_eq_of_length_le]

private theorem unchanged (h : liveAt s i = .ok v) : s.set! i (some v) = s := by
  cases h' : s[i]? with
  | none => simp [liveAt,h'] at h
  | some old =>
    cases old with
    | none => simp [liveAt,h'] at h
    | some a =>
      simp [liveAt,h'] at h
      subst v
      obtain ⟨bound,val⟩ := Array.getElem?_eq_some_iff.mp h'
      simp only [←val,Array.set!_eq_setIfInBounds,Array.setIfInBounds,dif_pos bound,Array.set_getElem_self]

private theorem exchange (slot : liveAt s d = .ok (.record xs)) (pos : readArg s arg = .ok k)
    (item : liveAt s src = .ok it) :
    ∃ ok, runOp p s m (.exchange d arg src) = .ok ⟨ok,
      (s.set! d (some (.record (xs.set k.toNat it)))).set! src (some (xs[k.toNat]?.getD it)),m⟩ := by
  rw [Storage.array.exchange slot pos item]
  simp only [Framed.Indexed.Edits.cell?,Framed.Indexed.Edits.set]
  cases h : xs[k.toNat]? with
  | some v => exact ⟨true,rfl⟩
  | none =>
    have bound : xs.length ≤ k.toNat := List.getElem?_eq_none_iff.mp h
    exact ⟨false,by rw [List.set_eq_of_length_le bound, Option.getD_none,unchanged slot,unchanged item]⟩

theorem park (u : Given b) (kind : b.kind = .array n) (ok : b.present = true)
    (slot : liveAt s d = .ok (u.env.object .front)) (pos : readArg s arg = .ok u.x.index)
    (item : liveAt s src = .ok u.x.last) :
    ∃ ok, runOp p s m (.exchange d arg src) = .ok ⟨ok,
      (s.set! d (some (u.env.object .parked))).set! src (some u.x.old),m⟩ := by
  obtain ⟨xs,hit⟩ := u.splitAt kind ok
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have displaced : u.x.front[u.x.index.toNat]?.getD u.x.last = u.x.old := by
    rw [xs,List.getElem?_append] at hit
    split at hit
    · simp [hit]
    · have h : u.x.index.toNat = u.x.front.length := by simp [xs] at bound; omega
      simpa [h,List.getElem?_eq_none (Nat.le_refl u.x.front.length)] using hit
  rw [←displaced]
  exact exchange slot pos item

theorem restore (u : Given b) (slot : liveAt s d = .ok (u.env.object .parked))
    (pos : readArg s arg = .ok u.x.index) (item : liveAt s src = .ok u.y.item) :
    ∃ ok, runOp p s m (.exchange d arg src) = .ok ⟨ok,
      (s.set! d (some (u.env.object .restored))).set! src (some (u.env.object .tail)),m⟩ := by
  simp only [env,object] at slot ⊢
  obtain ⟨ok,effect⟩ := exchange (p := p) (m := m) slot pos item
  refine ⟨ok,?_⟩
  rw [effect,List.set_set]
  split <;> rename_i inside
  · rw [List.getElem?_set_self inside]; rfl
  · have large := Nat.le_of_not_gt inside
    rw [List.set_eq_of_length_le (a := u.x.last) large,List.getElem?_eq_none large]; rfl

end Vive.Compiler.Correspondence.ResidentEdit.Given
