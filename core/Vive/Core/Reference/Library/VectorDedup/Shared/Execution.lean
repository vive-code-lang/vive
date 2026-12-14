-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Shared.Decision

/-! One left-to-right fold for the prefix and compact loop, including ordinary refusals. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine

namespace Prefix

/-- Split the budget at the return from the prefix search. The continuation
    starts after its real call with the loan and policy restored. -/
def Via (p : Checked) (q : CheckedProc) (i : Input) (pol : RunPolicy) (limit : Nat)
    (f : Frame) (m : Memory) (ok : Bool) (out : Slots) (mem : Memory) :=
  ∃ (pos : Option Nat) (mid : State) (n k : Nat),
    Returns p pol n f m pos.isSome (i.reply mid pos) mid.memory ∧
    Returns p pol k (i.resume q mid pos) mid.memory ok out mem ∧ n+k ≤ limit

theorem walk (g : Certificate p q) (i : Input) (h : Walk g.h pol input a ok output b ticks) :
    ∀ (side : Bool) (kept : List Value) (x : Value) (xs : List Value),
      input = x::xs → i.items = kept ++ input →
      Via p q i pol (ticks+12*xs.length+15) ⟨g.seek.proc,pc side,entry i a (kept.length+1) side x⟩
        a.memory ok (slots i.cap (kept ++ output) b) b.memory := by
  induction h with
  | empty => intro _ _ _ _ eq;cases eq
  | last =>
    intro side kept _ _ eq present;cases eq
    rw [←present]
    exact ⟨some i.items.length,_,5,4,exhausted g i _ side present,Resume.exhausted g i _,by omega⟩
  | @rejected a y x b n xs r =>
    intro side kept _ _ eq present;cases eq
    rw [←present]
    have stop := compare g i side present r (rejected g i b side x y (kept.length+1))
    exact ⟨none,b,_,2,stop,Resume.rejected g i b,by omega⟩
  | @distinct a y x b n xs ok ys c k r rest ih =>
    intro side kept _ _ eq present;cases eq
    have next := ih (!side) (kept++[x]) y xs rfl (by simp [List.append_assoc,present])
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at next
    obtain ⟨pos,mid,first,last,scan,done_,limit⟩ := next
    have pass := compare g i side present r (different g i b side x (kept.length+1) scan)
    exact ⟨pos,mid,_,last,pass,done_,by simp only [List.length_cons];omega⟩
  | @consumed a y x b v n d m xs ok ys c k r nz dispose rest _ =>
    intro side kept _ _ eq present;cases eq
    have found := compare g i side present r (matched g i b side x y kept.length v nz)
    let l := i.layout kept
    have tail_ := Compact.walk g l rest false kept.toArray 1 x xs rfl
    have first := Compact.settle (gaps:=0) g l true dispose tail_
    have done_ := Resume.duplicate g i b kept present first
    exact ⟨some kept.length,b,_,_,found,done_,by simp only [List.length_cons];omega⟩
  | @interrupted a y x b v n d m xs r nz dispose =>
    intro side kept _ _ eq present;cases eq
    have found := compare g i side present r (matched g i b side x y kept.length v nz)
    let l := i.layout kept
    have tail_ := Compact.interrupted (pol:=pol) g l true d kept.toArray 1 x xs
    have first := Compact.settle (gaps:=0) g l true dispose tail_
    have done_ := Resume.duplicate g i b kept present first
    exact ⟨some kept.length,b,_,_,found,done_,by simp only [List.length_cons];omega⟩

end Prefix

/-- The search and both compact lanes implement the same adjacent fold.
    In particular, the decision that ends the search is used exactly once. -/
theorem Certificate.executes (g : Certificate p q) (cap : Nat) (fit : xs.length < UInt64.size)
    (h : Walk g.h pol xs a ok ys b ticks) :
    Returns p pol (ticks+12*xs.length+10) (frame q (slots cap xs a)) a.memory ok (slots cap ys b) b.memory := by
  let i : Input := ⟨cap,xs,fit⟩
  have reached : Prefix.Via p q i pol (ticks+12*xs.length+8) (frame g.seek.proc (i.reply a))
      a.memory ok (slots cap ys b) b.memory := by
    cases xs with
    | nil =>
      cases h
      exact ⟨some 0,_,4,4,Prefix.empty g i _ rfl,Resume.exhausted g i _,by decide⟩
    | cons x xs =>
      obtain ⟨pos,mid,n,k,scan,tail_,limit⟩ := Prefix.walk g i h false [] x xs rfl rfl
      have start_ := Prefix.start g i a rfl scan
      exact ⟨pos,mid,_,k,start_,tail_,by simp only [List.length_cons];omega⟩
  obtain ⟨pos,mid,n,k,scan,tail_,bound⟩ := reached
  let s := i.start a none false
  let borrowed := i.start a none true
  have loan : runOp pol s a.memory (.borrow 6 0 {}) = .ok ⟨true,borrowed,a.memory⟩ := rfl
  have called := g.seek.call (s:=borrowed) (g.body.site 1) rfl scan (Nat.le_refl 3) rfl tail_
  rw [frame,entry_vacant_locals g.body.vacant]
  exact (called.before (step (g.body.site 0) loan)).extend (by omega)

end Vive.Core.Reference.Library.VectorDedup.Shared
