-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Image

/-! An executed local transfer can only jump to a label named by
    its C statement. The checked worker contains that destination. -/
namespace ViveProofs.Renderer.Views.Group
open Vive C.Views
open Core.Native.ViewC.Group (Member labeled)
variable {b : Block} {t : Transfer} {u : Frame}

private theorem access_label (h : C.Views.access vars cond_ t s m = some u) :
    u.label ∈ t.success :: t.failure.toList := by
  obtain ⟨test_,_,tail⟩ := Option.bind_eq_some.mp h
  cases test_
  · obtain ⟨dst,eq,e⟩ := Option.bind_eq_some.mp tail
    cases e
    simp [eq]
  · obtain ⟨idx,_,lookup⟩ := Option.bind_eq_some.mp tail
    split at lookup
    all_goals
      obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp lookup
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp more
      obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp last
      cases e
      exact .head _

private theorem target (run_ : b.eval vars slots heap = some (.running u)) : u.label ∈ b.targets := by
  cases b with
  | call _ => cases run_
  | ret _ => cases run_
  | jump l => cases run_; exact .head _
  | assign p e l =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp run_
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some.mp next
    cases ret
    exact .head _
  | branch c y n =>
    obtain ⟨flag,_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    cases flag <;> simp [Block.targets]
  | byte cond t =>
    obtain ⟨_,access_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact access_label access_

theorem startLabel (f : Member p texts) : labeled f 0 := by
  have initial := f.linked.1
  rw [f.layout.1] at initial
  exact initial

theorem nextLabel {f : Member p texts} (fetch : f.worker.fetch l = some b)
    (run_ : b.eval f.worker.vars slots heap = some (.running ⟨C.label k,out,after⟩)) : labeled f k := by
  obtain ⟨as,bs,list,_⟩ := List.lookup_eq_some_iff.mp fetch
  have row : (l,b) ∈ f.worker.blocks := by rw [list]; simp
  exact f.linked.2 _ row _ (target run_)

end ViveProofs.Renderer.Views.Group
