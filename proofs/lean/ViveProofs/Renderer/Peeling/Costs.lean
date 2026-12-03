-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Driver

/-! An execution of n hot C blocks corresponds to between n and 2n
    cold C blocks, with the same service state and active/suspended
    objects. Termination is equivalent under unbounded fuel. -/
namespace ViveProofs.Renderer.Peeling.Driver
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {hot cold : Config σ} (service : Handler σ) {xs ys : List String}

private theorem one (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Together (run service xs 1 hot) (run service ys k cold) := by
  obtain ⟨h,s⟩ := hot
  obtain ⟨c,t⟩ := cold
  obtain ⟨match_,rfl⟩ := rel
  cases match_ with
  | done => exact ⟨1,by omega,by omega,by rw [done,done];exact ⟨.done,rfl⟩⟩
  | undefined => exact ⟨1,by omega,by omega,by rw [stuck,stuck];exact ⟨.undefined,rfl⟩⟩
  | active p held stack =>
    obtain same | later := takes service (paired units p stack typed.1 held) s
    · exact ⟨1,by omega,by omega,by simpa only [next,zero] using same⟩
    · exact ⟨2,by omega,by omega,by simpa only [next,zero] using later⟩

theorem cost (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ 2*n ∧ Together (run service xs n hot) (run service ys k cold) := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,by simpa only [zero] using rel⟩
  | succ n ih =>
    obtain ⟨k,lo,hi,eq⟩ := ih
    obtain ⟨m,enough,bound,ok⟩ := one service units (initial service _ typed) eq
    exact ⟨k+m,by omega,by omega,by rw [append,append];exact ok⟩

private theorem returned (same : Together hot cold) : hot = (.returned flag out,t) ↔ cold = (.returned flag out,t) := by
  obtain ⟨h,s⟩ := hot
  obtain ⟨c,v⟩ := cold
  obtain ⟨rel,rfl⟩ := same
  cases rel <;> simp

theorem returns_iff (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold) :
    (∃ n, run service xs n hot = (.returned flag out,t)) ↔
      ∃ n, run service ys n cold = (.returned flag out,t) := by
  constructor
  · rintro ⟨n,done⟩
    obtain ⟨k,_,_,eq⟩ := cost service units typed rel n
    exact ⟨k,(returned eq).mp done⟩
  · rintro ⟨n,done⟩
    obtain ⟨k,lo,_,eq⟩ := cost service units typed rel n
    exact ⟨n,(returned eq).mpr (remains service lo done)⟩

private theorem safe (same : Together hot cold) (ok : cold.1 ≠ .undefined) : hot.1 ≠ .undefined := by
  obtain ⟨h,s⟩ := hot
  obtain ⟨c,v⟩ := cold
  obtain ⟨rel,_⟩ := same
  cases rel <;> simp_all

theorem defined (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold)
    (ok : ∀ n, (run service ys n cold).1 ≠ .undefined) : (run service xs n hot).1 ≠ .undefined := by
  obtain ⟨k,_,_,eq⟩ := cost service units typed rel n
  exact safe eq (ok k)

end ViveProofs.Renderer.Peeling.Driver
