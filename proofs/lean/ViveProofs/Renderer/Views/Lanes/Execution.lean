-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Passage

/-! The complete speculative scan corresponds to a prefix of the
    underlying scalar loop. Every reached load is defined, even
    in the group that encounters a rejecting byte. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}

open C.Views.Program (Passage advance)
variable {get : C.Views.Program.Resolver}
variable {k : Shape w p}

theorem iterate (valid : Readable a heap) (h : At k s a i end_) (allowed : Guarded i end_ a.len n)
    (budget : ∀ b ∈ batches, p.method.fits b) :
    ∃ amount t, p.iterate w.vars a heap batches s i n = some (amount,t) ∧ Tour get w ks heap p (amount*cost w p) s t := by
  induction n using Nat.strongRecOn generalizing s i batches with
  | ind n ih =>
    have done_ : Tour get w ks heap p (0*cost w p) s s := by simpa using (show Tour get w ks heap p 0 s s from .done)
    induction batches with
    | nil => exact ⟨0,s,by simp [Plan.iterate],done_⟩
    | cons b bs more =>
      have fits : ∀ c ∈ bs, p.method.fits c := fun c hc => budget c (List.mem_cons_of_mem b hc)
      have rest := more fits
      rw [Plan.iterate]
      split
      · rename_i cond_
        have fit := allowed (by omega)
        have part := smaller fit cond_.2
        obtain ⟨xs,read,size⟩ := samples_exist valid part
        obtain ⟨test_,ok,every⟩ := tested k.defined xs
        have bound : Budget p.method 0 xs.length := size.symm ▸ reserve (budget b (by simp))
        have sub : p.method.subtotal xs = some (fold p.method xs) := by simpa [Method.subtotal] using subtotal bound
        simp only [bind,Option.bind,read,sub,ok]
        cases test_
        · cases b.once
          · exact rest
          · exact ⟨0,s,rfl,done_⟩
        · obtain ⟨last,hit,trail⟩ := group (get:=get) (ks:=ks) h cond_.1 part read (every.mp rfl)
          let next := cursor i (b.size n)
          have ready : ∀ c ∈ (if b.once then bs else b::bs), p.method.fits c := by split <;> assumption
          obtain ⟨m,t,run_,pass⟩ := ih (n-b.size n) (by omega) (h.published last (fold p.method xs) next) (fun _ => tail fit cond_.2) ready
          refine ⟨b.size n+m,t,?_,?_⟩
          · change p.iterate w.vars a heap (if b.once then bs else b::bs) (publish k s last (fold p.method xs) (i+(b.size n).toUInt64)) (i+(b.size n).toUInt64) (n-b.size n) = some (m,t) at run_
            simp [hit,h.commit,run_]
          · rw [Nat.add_mul,Nat.add_comm]
            exact trail.then_ pass
      · exact rest

theorem run (valid : Readable a heap) (h : At k s a i end_) :
    ∃ amount t, p.run w.vars s heap = some (amount,t) ∧ Tour get w ks heap p (amount*cost w p) s t := by
  unfold Plan.run
  simp only [bind,Option.bind,integer h.index,integer h.stopAt]
  split
  · rw [h.descriptor]
    exact iterate valid h (window p.range) k.budget
  · exact ⟨0,s,rfl,by simpa using (show Tour get w ks heap p 0 s s from .done)⟩

theorem opens (k : Shape w p) : advance get w ⟨p.fallback,s,heap⟩ ks =
    Program.ordinary get w ⟨p.fallback,s,heap⟩ ks := by
  have rows := k.steps
  generalize cost w p = n at rows
  cases rows with
  | more hit op _ =>
    rw [advance,hit]
    cases op <;> rfl
end ViveProofs.Renderer.Views.Lanes
