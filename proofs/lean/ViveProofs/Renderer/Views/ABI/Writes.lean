-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Caller
import ViveProofs.Renderer.Views.Aliases

/-! Publishing staged results updates their eight-byte word objects.
    The caller can read back each word in its native byte order.
    Other coordinates retain the bytes produced by the worker. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C.Views
variable {h : Caller} {values : List UInt64} {m final : Heap} {keys : List (Nat × Nat)}

@[simp] theorem position_iff {k : Nat × Nat} : k ∈ positions n ↔ k.1 < n ∧ k.2 < 8 := by
  rcases k with ⟨i,j⟩
  simp [positions]

def Separate (h : Caller) (keys : List (Nat × Nat)) :=
  ∀ k ∈ keys, ∀ j ∈ keys, h.loc k = h.loc j → k = j

def Apart (h : Caller) (keys : List (Nat × Nat)) (p : Location) :=
  ∀ k ∈ keys, h.loc k ≠ some p

structure Writes (h : Caller) (values : List UInt64) (keys : List (Nat × Nat)) (m final : Heap) : Prop where
  written : ∀ k ∈ keys, (h.loc k).bind (·.load? final) = some (atByte h.bigEndian values[k.1]! k.2)
  kept : ∀ p, Apart h keys p → p.load? final = p.load? m

private theorem put (values : List UInt64) (ready : ∀ k ∈ keys, ∃ p, h.loc k = some p ∧ p.live m)
    (sep : Separate h keys) : ∃ out, putResults h values m keys = some out ∧ Writes h values keys m out := by
  induction keys generalizing m with
  | nil => exact ⟨m,rfl,by simp,fun _ _ => rfl⟩
  | cons k ks ih =>
    let b := atByte h.bigEndian values[k.1]! k.2
    obtain ⟨p,where_,live⟩ := ready k (.head _)
    have more : ∀ j ∈ ks, ∃ q, h.loc j = some q ∧ q.live (p.put m b) := by
      intro j member
      obtain ⟨q,place,valid⟩ := ready j (.tail k member)
      exact ⟨q,place,(live_after live).mpr valid⟩
    obtain ⟨out,ran,w⟩ := ih more (fun i a j b => sep i (.tail k a) j (.tail k b))
    refine ⟨out,by simpa [putResults,where_,Location.store?,live,b] using ran,?_,?_⟩
    · intro j member
      by_cases last : j ∈ ks
      · exact w.written j last
      have eq : j = k := (List.mem_cons.mp member).resolve_right last
      subst j
      have none_ : Apart h ks p := by
        intro j in_ ptr
        exact last ((sep j (.tail k in_) k (.head _) (ptr.trans where_.symm)) ▸ in_)
      rw [where_,Option.some_bind,w.kept p none_,resolves live,if_pos rfl]
    · intro q other
      have neq : q ≠ p := fun eq => other k (.head _) (eq ▸ where_)
      rw [w.kept q (fun j mem => other j (.tail k mem)),resolves live,if_neg neq]

theorem publication (ready : Objects h values.length m) (apart : Separate h (positions values.length)) :
    ∃ out, publish h values m = some out ∧ Writes h values (positions values.length) m out :=
  put values ready apart

theorem mapValues {f : α → Option β} {g : α → β} (on : ∀ i ∈ xs, f i = some (g i)) :
    List.mapM f xs = some (List.map g xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons,on x (.head _),ih (fun y mem => on y (.tail x mem))]
    rfl

theorem decoded (big : Bool) (x : UInt64) :
    (ByteIO.decode big ((List.range 8).map (atByte big x))).toUInt64 = x := by
  have bytes : (List.range 8).map (atByte big x) = ByteIO.encode big 8 x.toNat := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [atByte,List.getElem?_eq_getElem hj]
  rw [bytes,ByteIO.decode_encode]
  have fit : x.toNat < 256^8 := x.toNat_lt
  rw [Nat.mod_eq_of_lt fit]
  simp

theorem Writes.read (effect : Writes h values (positions values.length) m final) (inside : i < values.length) :
    h.read i final = some values[i]! := by
  have lanes : ∀ j ∈ List.range 8, (h.loc (i,j)).bind (·.load? final) = some (atByte h.bigEndian values[i]! j) :=
    fun j hj => effect.written (i,j) (position_iff.mpr ⟨inside,List.mem_range.mp hj⟩)
  rw [Caller.read,mapValues lanes]
  simp [decoded]

end ViveProofs.Renderer.Views.ABI
