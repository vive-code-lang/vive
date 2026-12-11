-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Algebra
import Vive.C.Sync.Native.Interpret

/-! Every successful symbolic block step is a concrete C step after interpretation, including activation and restoration through calls. Consequently a finite symbolic prefix ending at a provider, fork or return has exactly the same endpoint for every sufficiently large private instruction budget. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Map Preserves init assign)
namespace Bind
variable (f : Map W V X Y)

theorem assign_ (v : Cursor W V) : (cursor f v).write (f.store s) l = cursor f (v.write s l) := by
  unfold Cursor.write
  change Cursor.mk ((frame f v.frame).write _ _) _ = _
  rw [write]
  rfl

theorem invoke : Native.invoke p (cursor f c) site = (Native.invoke p c site).map (move f) := by
  unfold Native.invoke
  rw [show (cursor f c).frame = frame f c.frame from rfl,capture]
  cases c.frame.capture site.args
  · rfl
  · rename_i args
    simp only [Option.map,bind,Option.bind]
    cases Native.resolve p site
    · rfl
    · rename_i w
      simp only [start]
      cases Native.start w (site.args.map Callback.Workers.Actual.mode) args <;> rfl

theorem stop : Native.stop (cursor f c) b = (Native.stop c b).map (move f) := by
  unfold Native.stop
  simp only [cursor,returned,stack]
  cases c.stack
  · rfl
  · rename_i r rs
    simp only [List.map_cons]
    rw [show List.map (save f) rs = stack f rs from rfl,back]
    cases Native.back r rs (c.frame.ret b) <;> rfl

theorem split_ : Native.split_ p (cursor f s) b = (Native.split_ p s b).map (move f) := by
  unfold Native.split_
  rw [show (cursor f s).frame = frame f s.frame from rfl,launch,launch]
  cases Native.launch p s.frame b.left <;> cases Native.launch p s.frame b.right <;> rfl

variable {f : Map W V X Y} (alg : Preserves f a b)
include alg

theorem block (ran : Native.block p a s op = some y) : Native.block p b (cursor f s) op = some (move f y) := by
  cases op <;> try contradiction
  case call c => change Native.invoke _ _ _ = _ at ran ⊢; rw [invoke,ran]; rfl
  case ret tag => change Native.stop _ _ = _ at ran ⊢; rw [stop,ran]; rfl
  case fork v => change Native.split_ _ _ _ = _ at ran ⊢; rw [split_,ran]; rfl
  all_goals
    simp only [Native.block] at ran ⊢
    obtain ⟨z,next_,rfl⟩ := Option.map_eq_some'.mp ran
    rw [show init (cursor f s).frame.cells = f.store (init s.frame.cells) from f.initial]
  case extract =>
    rcases z with ⟨l,t⟩
    rw [alg.extraction next_]; exact congrArg (some ∘ Step.cont) (assign_ f s)
  case set => rw [alg.writes,next_]; exact congrArg (some ∘ Step.cont) (assign_ f s)
  case branch => rw [alg.compare next_]; exact congrArg (some ∘ Step.cont) (assign_ f s)

theorem step (r : Native.step p a s = some v) : Native.step p b (cursor f s) = some (move f v) := by
  obtain ⟨op,at_,next_⟩ := Option.bind_eq_some.mp r
  unfold Native.step
  rw [show (cursor f s).frame.fn = s.frame.fn from rfl,show (cursor f s).frame.pc = s.frame.pc from rfl,at_]
  exact block alg next_

theorem seek (r : Native.seek p a n s = some v) (budget : n ≤ m) : Native.seek p b m (cursor f s) = some (head f v) := by
  induction n generalizing m s with
  | zero => cases r
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Native.seek] at r ⊢
      obtain ⟨next_,at_,finish⟩ := Option.bind_eq_some.mp r
      rw [step alg at_]
      cases next_
      · exact ih finish (by omega)
      · cases finish
        rfl

end Bind

end Vive.C.Sync.Native
