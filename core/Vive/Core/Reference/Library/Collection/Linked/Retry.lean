-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.ReserveProof

/-! A single injected denial of the slot request can be retried
    under the same policy. The second call reuses the link space
    charged by the first and makes exactly one additional attempt. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Reserve
variable (r : Request)
def words_ (r : Request) := target r * 2
def delta (r : Request) := words_ r-r.arena.links.size
def slots (r : Request) := target r-r.arena.cap
def attempt (r : Request) := r.mem.attempts + if delta r=0 then 0 else 1
structure Transient (r : Request) : Prop where
  grows : r.arena.cap<r.n.toNat
  fit : r.n.toNat≤limit
  room : r.mem.held+delta r+slots r≤r.policy.maxElements
  deny : r.policy.denyAttempt=some (attempt r)
def staged (r : Request) := {r.mem with held:=r.mem.held+delta r,attempts:=attempt r}
def retry (r : Request) : Request :=
  {r with
    arena:=r.arena.grow (words_ r) 0
    bound:=by simpa using r.bound
    mem:={staged r with attempts:=attempt r+1}}
def settled (r : Request) : State :=
  {r.toState with
    arena:=r.arena.grow (words_ r) (target r)
    mem:={r.mem with held:=r.mem.held+delta r+slots r,attempts:=attempt r+2}}
variable {r}
theorem positive (h : Transient r) : slots r ≠ 0 := by
  have t := target_large r; have p := h.grows; unfold slots; omega
theorem initial (h : Transient r) : Reference.request r.policy r.mem (delta r)=(true,staged r) := by
  have room := h.room
  have capacity : r.mem.held+delta r≤r.policy.maxElements := by omega
  by_cases zero : delta r=0 <;> simp [Reference.request,h.deny,staged,attempt,zero,capacity]
theorem interrupted (h : Transient r) : Reference.request r.policy (staged r) (slots r)=(false,(retry r).mem) := by
  simp [retry,Reference.request,positive h,h.deny,staged]
theorem resumed (h : Transient r) :
    Reference.request r.policy (retry r).mem (slots r)=(true,(settled r).mem) := by
  simp [retry,Reference.request,positive h,h.deny,staged,settled,h.room]
@[simp] theorem start (r : Request) : (retry r).arena.cap=r.arena.cap := by simp [retry]
@[simp] theorem same (r : Request) : target (retry r)=target r := by simp [target,retry]
@[simp] theorem remaining (r : Request) : delta (retry r)=0 := by
  rw [delta,words_,same]; simp [retry,Arena.grow,words_]; omega
theorem trace (h : Transient r) : after r=⟨false,(retry r).toState⟩ := by
  rw [after,if_neg (Nat.not_le_of_gt h.grows),if_pos h.fit]
  have one := initial h
  have two := interrupted h
  unfold slots at two
  unfold delta words_ at one
  simp only [pay,one,two,↓reduceIte,Bool.false_eq_true]
  rfl
private theorem reuse (r : Request) :
    (retry r).arena.grow (words_ r) (target r) = r.arena.grow (words_ r) (target r) := by
  have b : words_ r≤(IndexedBuffer.extend r.arena.links (words_ r) 0).size := by simp; omega
  simp [retry,Arena.grow,already b]
theorem restored (h : Transient r) : after (retry r)=⟨true,settled r⟩ := by
  have sys : (retry r).policy=r.policy := rfl
  have n : (retry r).n=r.n := rfl
  have credit : words_ r-(retry r).arena.links.size=0 := by
    have v := remaining r; rw [delta,words_,same] at v; exact v
  have one : Reference.request r.policy (retry r).mem (words_ r-(retry r).arena.links.size)=(true,(retry r).mem) := by
    rw [credit]; rfl
  have two := resumed h
  have folded := reuse r
  unfold words_ at one folded
  unfold slots at two
  simp only [after,same,n,start,Nat.not_le_of_gt h.grows,h.fit,↓reduceIte,pay,sys,one,two,folded]
  rfl
end Reserve
end Linked

end Vive.Core.Reference.Library.Collection
