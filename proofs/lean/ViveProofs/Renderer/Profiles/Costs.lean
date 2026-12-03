-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Profiles.Driver

/-! For every fuel budget on the first side, a budget from n to 2n
    on the second side reaches the matching state. We can therefore
    transport termination and absence of undefined behavior both ways. -/
namespace ViveProofs.Renderer.Profiles.Driver
open Vive.C.Scalar
variable {l r : Config σ} (service : Handler σ) {xs ys : List String} {rel : Relation} {out : Store → Store}

private theorem one (proof : System rel out xs ys) (paired : Together rel l r) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Together rel (run service xs 1 l) (run service ys k r) := by
  obtain ⟨x,s⟩ := l
  obtain ⟨y,t⟩ := r
  obtain ⟨valid,rfl⟩ := paired
  cases proof.inspect valid with
  | done => exact ⟨1,by omega,by omega,by rw [done,done]; exact ⟨valid,rfl⟩⟩
  | stuck => exact ⟨1,by omega,by omega,by rw [stuck,stuck]; exact ⟨valid,rfl⟩⟩
  | active compare =>
    obtain same | later := takes service proof.stuck compare s
    · exact ⟨1,by omega,by omega,by simpa only [next,zero] using same⟩
    · exact ⟨2,by omega,by omega,by simpa only [next,zero] using later⟩

theorem cost (proof : System rel out xs ys) (paired : Together rel l r) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ 2*n ∧ Together rel (run service xs n l) (run service ys k r) := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,by simpa only [zero] using paired⟩
  | succ n ih =>
    obtain ⟨k,lo,hi,eq⟩ := ih
    obtain ⟨m,enough,bound,ok⟩ := one service proof eq
    exact ⟨k+m,by omega,by omega,by rw [append,append];exact ok⟩

private theorem returned (proof : System rel out xs ys) (same : Together rel l r) :
    l = (.returned flag dest,t) ↔ ∃ d, out d = dest ∧ r = (.returned flag d,t) := by
  obtain ⟨h,s⟩ := l
  obtain ⟨c,v⟩ := r
  obtain ⟨valid,rfl⟩ := same
  cases proof.inspect valid <;> simp [and_assoc,and_comm,and_left_comm]

theorem returns_iff (proof : System rel out xs ys) (paired : Together rel l r) :
    (∃ n, run service xs n l = (.returned flag dest,t)) ↔
      ∃ d, out d = dest ∧ ∃ n, run service ys n r = (.returned flag d,t) := by
  constructor
  · rintro ⟨n,done⟩
    obtain ⟨k,_,_,eq⟩ := cost service proof paired n
    obtain ⟨d,hd,got⟩ := (returned proof eq).mp done
    exact ⟨d,hd,k,got⟩
  · rintro ⟨d,hd,n,done⟩
    obtain ⟨k,lo,_,eq⟩ := cost service proof paired n
    exact ⟨n,(returned proof eq).mpr ⟨d,hd,remains service lo done⟩⟩

private theorem lost (proof : System rel out xs ys) (same : Together rel l r) :
    l.1 = .undefined ↔ r.1 = .undefined := by
  obtain ⟨h,s⟩ := l
  obtain ⟨c,v⟩ := r
  cases proof.inspect same.1 <;> simp

private theorem remainsLost (le : n ≤ k) (at_ : (run service ys n r).1 = .undefined) :
    (run service ys k r).1 = .undefined := by
  rw [show k = n+(k-n) by omega,append]
  cases eq : run service ys n r with
  | mk y s => rw [eq] at at_; cases at_; rw [stuck]

theorem defined (proof : System rel out xs ys) (paired : Together rel l r) :
    (∀ n, (run service xs n l).1 ≠ .undefined) ↔ (∀ n, (run service ys n r).1 ≠ .undefined) := by
  constructor
  · intro ok n fail
    obtain ⟨k,lo,_,eq⟩ := cost service proof paired n
    exact ok n ((lost proof eq).mpr (remainsLost service lo fail))
  · intro ok n fail
    obtain ⟨k,_,_,eq⟩ := cost service proof paired n
    exact ok k ((lost proof eq).mp fail)

end ViveProofs.Renderer.Profiles.Driver
