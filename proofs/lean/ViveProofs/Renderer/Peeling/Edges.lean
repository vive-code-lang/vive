-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Peeling.Writes

/-! A completed block uses one of its syntactic successors. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling

private theorem action {a : Action} (fired : a.exec addr k s ops = some out) :
    destination a = some out.label ∨ ∃ st, k st = some out := by
  cases a with
  | initializeConst | assign =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp fired
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
    exact .inr ⟨_,done⟩
  | branch =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp fired
    split at rest
    · cases rest; exact .inl rfl
    · exact .inr ⟨_,rest⟩
  | overflow =>
    obtain ⟨_,_,first⟩ := Option.bind_eq_some.mp fired
    obtain ⟨_,_,second⟩ := Option.bind_eq_some.mp first
    obtain ⟨_,_,third⟩ := Option.bind_eq_some.mp second
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp third
    split at next
    · cases next; exact .inl rfl
    · exact .inr ⟨_,next⟩

private theorem steps (xs : List Action)
    (fired : executeWith ops addr xs (fun s => some ⟨dest,s.store⟩) s = some out) :
    out.label = dest ∨ ∃ a ∈ xs, destination a = some out.label := by
  induction xs generalizing s with
  | nil => cases fired; exact .inl rfl
  | cons a xs ih =>
    rcases action fired with here | ⟨_,more⟩
    · exact .inr ⟨a,.head _,here⟩
    · rcases ih more with next | ⟨b,mem,last⟩
      · exact .inl next
      · exact .inr ⟨b,.tail _ mem,last⟩

theorem edge {f : Fragment} (ran : f.exec addr s ops = some out) : out.label ∈ edges (.transfer f) := by
  simpa [edges] using steps _ ran

theorem exit_edge (site : Invocation) (flag : Bool) : site.exit flag ∈ edges (.call site) := by
  cases flag <;> simp [edges,Invocation.exit]

end ViveProofs.Renderer.Peeling
