-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Prefix

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Scalar (Invocation)
open Vive.C.Objects.Group (Route)

variable (links : Linked hot cold)
include links

theorem forward (fuel : Nat) :
    ∃ k, k ≤ fuel ∧ fuel ≤ 2*k+1 ∧ Together (state hot sym base fuel s m) (Vive.C.Objects.Group.state cold sym base k s m) :=
  compress links (initial links) fuel

theorem backward (fuel : Nat) :
    ∃ k, fuel ≤ k ∧ k ≤ 2*fuel ∧ Together (state hot sym base k s m) (Vive.C.Objects.Group.state cold sym base fuel s m) :=
  expand links (initial links) fuel

omit links in
theorem Together.result (same : Together x y) :
    x.visible = .returned ok cells heap ↔ y.visible = .returned ok cells heap := by
  cases same <;> simp [Vive.C.Objects.Group.Next.visible]

omit links in
theorem Together.failed (same : Together x y) : x.visible = .undefined ↔ y.visible = .undefined := by
  cases same <;> simp [Vive.C.Objects.Group.Next.visible]

theorem results (sym : String) :
    (∃ fuel, run hot sym base fuel s m = .returned ok cells heap) ↔
      ∃ fuel, Vive.C.Objects.Group.run cold sym base fuel s m = .returned ok cells heap := by
  constructor
  · rintro ⟨k,done⟩
    obtain ⟨i,_,_,same⟩ := forward links (sym := sym) (base := base) (s := s) (m := m) k
    exact ⟨i,same.result.mp done⟩
  · rintro ⟨k,done⟩
    obtain ⟨i,_,_,same⟩ := backward links (sym := sym) (base := base) (s := s) (m := m) k
    exact ⟨i,same.result.mpr done⟩

omit links in
theorem Together.aborted (same : Together x y) :
    x.visible = .fault cells heap ↔ y.visible = .fault cells heap := by
  cases same <;> simp [Vive.C.Objects.Group.Next.visible]

theorem faults (sym : String) :
    (∃ fuel, run hot sym base fuel s m = .fault cells heap) ↔
      ∃ fuel, Vive.C.Objects.Group.run cold sym base fuel s m = .fault cells heap := by
  constructor
  · rintro ⟨k,done⟩
    obtain ⟨i,_,_,same⟩ := forward links (sym := sym) (base := base) (s := s) (m := m) k
    exact ⟨i,same.aborted.mp done⟩
  · rintro ⟨k,done⟩
    obtain ⟨i,_,_,same⟩ := backward links (sym := sym) (base := base) (s := s) (m := m) k
    exact ⟨i,same.aborted.mpr done⟩

omit links in
theorem Together.position (same : Together x y) (here : x = .go ac f ks) :
    ∃ c ck, ∃ p : Pair ac.body c, y = .go c (mapped p f) ck ∧ ks.map (·.slots) = ck.map (·.slots) ∧
      Ready ac.code.worker.vars f.slots ac.cache (p.plan.need f.label) := by
  cases same with
  | active p ok stack => cases here; exact ⟨_,_,p,rfl,stack.slots,ok⟩
  | _ => cases here

end ViveProofs.Renderer.Objects.Motion
