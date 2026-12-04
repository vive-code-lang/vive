-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Orders

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Compiler.Correspondence.Scheduling (phase)

namespace Order
variable {e : Session σ}
variable {schedule : Schedule} {x : State σ}

def Progress (e : Session σ) (i : Nat) (x : State σ) (b : Bits) := ∀ {n t s r},
  e.follows x.1 x.2 b (List.replicate n i) t s r → phase t = .live ∧ ∃ y, e.step i s t r = .ok y

/-- Progress at every prefix along a fixed selector is
    equivalent to one infinite run on that selector. -/
theorem continues : e.Forever b (fun _ => i) ↔ Progress e i e.begin_ b := by
  constructor
  · rintro ⟨states,grants,init,rfl,go⟩ n t s r path_
    have valid_ : ∀ {n j}, e.follows (states j).1 (states j).2 (grants j) (List.replicate n i) t s r →
        phase t = .live ∧ ∃ y, e.step i s t r = .ok y := by
      intro k
      induction k with
      | zero =>
        intro j path
        cases path
        exact ⟨(go j).1,_,(go j).2.1⟩
      | succ n ih =>
        intro j path
        cases path with
        | cons one more =>
          obtain ⟨_,next__,suffix⟩ := go j
          obtain ⟨l,r⟩ := Prod.mk.inj (Except.ok.inj (one.symm.trans next__))
          rw [l,r,←suffix] at more
          exact ih more
    rw [←init] at path_
    exact valid_ path_
  · intro valid_
    let P := {y : State σ × Bits // Progress e i y.1 y.2}
    have next__ (s : P) : ∃ y : P, phase s.val.1.1 = .live ∧ e.step i s.val.1.2 s.val.1.1 s.val.2 = .ok y.val.1 ∧
        y.val.2 = s.val.2.next (asked i s.val.1.1) := by
      obtain ⟨on,⟨t,w⟩,step⟩ := s.property (n := 0) .nil
      let r := s.val.2.next (asked i s.val.1.1)
      have more : Progress e i (t,w) r := fun {n} {_ _ _} tail => s.property (n := n+1) (.cons step tail)
      exact ⟨⟨((t,w),r),more⟩,on,step,rfl⟩
    let flow : Nat → P := Nat.rec ⟨(e.begin_,b),valid_⟩ (fun _ s => (next__ s).choose)
    exact ⟨fun i => (flow i).val.1,fun i => (flow i).val.2,rfl,rfl,fun i => (next__ (flow i)).choose_spec⟩

end Order

end ViveProofs.Scheduling.Admission.Dynamic
