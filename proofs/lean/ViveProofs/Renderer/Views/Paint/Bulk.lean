-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Model
import ViveProofs.Renderer.Views.Aliases

/-! Every load after a bulk fill observes the fill byte exactly in
    the written interval. Addresses in aliasing views use the
    shared allocation and their respective offsets. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

variable {j : Job} {m out : Heap} {n : Nat} {base q : Location}

def Room (j : Job) := j.start.toNat + j.count.toNat ≤ j.target.len.toNat

def position (j : Job) (n : Nat) := j.start+n.toUInt64

theorem Room.position (ok : Room j) (le : n ≤ j.count.toNat) : (position j n).toNat = j.start.toNat+n := by
  have hi := j.target.len.toNat_lt
  unfold Room at ok
  rw [Paint.position,UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' (show n < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem stop_ (j : Job) : position j j.count.toNat = j.stop := by simp [position,Job.stop]

def interval (base : Location) (start n : Nat) (q : Location) :=
  q.region = base.region ∧ base.offset+start ≤ q.offset ∧ q.offset < base.offset+start+n
instance : Decidable (interval base start n q) := by unfold interval; infer_instance

private theorem grows (base q : Location) (start n : Nat) :
    interval base start (n+1) q ↔ q = base.plus (start+n) ∨ interval base start n q := by
  cases base; cases q
  simp only [interval,Location.plus,Location.mk.injEq]
  omega

private theorem write (data : j.target.data = some base) (space : Room j) (le : n ≤ j.count.toNat)
    (h : j.write m (position j n) = some out) :
    let p := base.plus (j.start.toNat+n)
    p.live m ∧ out = p.put m j.color.toUInt8 := by
  simp [Job.write,Descriptor.store?,Descriptor.at?,data,space.position le,Location.store?] at h
  exact ⟨h.1,h.2.symm⟩

theorem unchangedSize (run_ : j.prefix m n = some out) : q.live out ↔ q.live m := by
  induction n generalizing out with
  | zero => cases Option.some.inj run_; rfl
  | succ n ih =>
    obtain ⟨now,prior,store⟩ := Option.bind_eq_some.mp run_
    obtain ⟨addr,_,put⟩ := Option.bind_eq_some.mp store
    simp [Location.store?] at put
    rw [←put.2,live_after put.1,ih prior]

theorem painted (data : j.target.data = some base) (space : Room j) (le : n ≤ j.count.toNat)
    (run_ : j.prefix m n = some out) :
    q.load? out = if interval base j.start.toNat n q then some j.color.toUInt8 else q.load? m := by
  induction n generalizing out with
  | zero =>
    cases Option.some.inj run_
    rw [if_neg (show ¬interval base j.start.toNat 0 q by unfold interval; omega)]
  | succ n ih =>
    obtain ⟨now,prior,store⟩ := Option.bind_eq_some.mp run_
    have small : n ≤ j.count.toNat := by omega
    obtain ⟨live,rfl⟩ := write data space small store
    rw [resolves live,ih small prior]
    simp only [grows]
    split <;> simp_all

theorem memset (data : j.target.data = some base) (space : Room j)
    (valid : ∀ i < j.count.toNat, (base.plus (j.start.toNat+i)).live m) :
    ∃ out, j.memset m = some out ∧ ∀ q, q.load? out =
      if interval base j.start.toNat j.count.toNat q then some j.color.toUInt8 else q.load? m := by
  have exists_ : ∀ n ≤ j.count.toNat, ∃ out, j.prefix m n = some out := by
    intro n le
    induction n with
    | zero => exact ⟨m,rfl⟩
    | succ n ih =>
      have small : n ≤ j.count.toNat := by omega
      obtain ⟨now,prior⟩ := ih small
      let p := base.plus (j.start.toNat+n)
      have ok : p.live now := (unchangedSize prior).mpr (valid n (by omega))
      refine ⟨p.put now j.color.toUInt8, Option.bind_eq_some.mpr ⟨now,prior,?_⟩⟩
      change j.write now (position j n) = _
      simp [Job.write,Descriptor.store?,Descriptor.at?,data,space.position small,Location.store?,p] at *
      exact ok
  obtain ⟨after,done⟩ := exists_ j.count.toNat (Nat.le_refl _)
  exact ⟨after,done,fun _ => painted data space (Nat.le_refl _) done⟩

end ViveProofs.Renderer.Views.Paint
