-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.Rows
import ViveProofs.Renderer.Views.Scan.Closure

/-! Simulate the sequence of unsigned byte comparisons in the
    projected loop. The physical slots are held until the eventual
    shared return route is known. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {get : Program.Resolver} {w : C.Views.Worker} {f state : Frame}

private theorem picked (edges : C.Views.Scan.Edges) (ne : a ≠ b) :
    edges.choose (C.Views.Scan.order a b) = if a < b then edges.less else edges.greater := by
  unfold C.Views.Scan.order
  rw [if_neg ne]
  split <;> rfl

theorem advance (track : Tracked w ks current f state) :
    CountedLoop.Follows (Program.advance get w state ks) (Program.scan w f current ks) := by
  obtain ⟨back,state_⟩ := track
  cases state_ with
  | done finish same => exact closure finish same back
  | @active c p g real target loc m h =>
    let prior : Frame := ⟨label p c,target,m⟩
    rw [CountedLoop.project (f:=prior) h.line]
    change CountedLoop.Follows (CountedLoop.next w ks ((p.row c.job.plan c.phase.point).block.eval w.vars target m)) _
    rcases c with ⟨job,i,phase⟩
    have tail : ∀ r, Tail w (job.plan.edges.choose r) := h.shape.tail
    simp only [Program.scan]
    cases phase with
    | test =>
      simp only [Phase.point]
      rw [h.test]
      by_cases yes : i < job.stop
      · simp only [if_pos yes,Cursor.next,Cursor.stage]
        exact .comparing ⟨back,.active (h.stage (ph:=job.plan.enter)
          (by unfold Plan.enter; split <;> exact yes)
          (by cases e : job.plan.loadAfter.isSome <;> simp [Plan.enter,Phase.point,Plan.points,e]))⟩
      · simp only [if_neg yes,Cursor.next,Cursor.stage]
        exact .comparing ⟨back,.done (tail .eq) h.shared⟩
    | bind =>
      exact .comparing ⟨back,.active (h.stage (ph:=.left) h.temp (by simp [Phase.point,Plan.points]))⟩
    | left =>
      simp only [Phase.point]
      rw [h.first h.temp]
      simp only [Cursor.next]
      cases job.left.load? m i
      · exact .same
      · exact .comparing ⟨back,.active (h.left _ h.temp)⟩
    | right a =>
      simp only [Phase.point]
      rw [h.second h.temp.1]
      simp only [Cursor.next]
      cases job.right.load? m i
      · exact .same
      · exact .comparing ⟨back,.active (h.right _ h.temp)⟩
    | check a b =>
      simp only [Phase.point]
      rw [h.same h.temp]
      by_cases eq : a = b
      · simp only [Cursor.next,if_pos eq]
        exact .comparing ⟨back,.active (h.stage (ph:=job.plan.step)
          (by unfold Plan.step; split <;> exact h.temp.1)
          (by cases e : job.plan.incAfter.isSome <;> simp [Plan.step,Phase.point,Plan.points,e]))⟩
      · by_cases shared : job.plan.edges.less = job.plan.edges.greater
        · have same : job.plan.edges.choose (C.Views.Scan.order a b) = job.plan.edges.less := by
            rw [picked _ eq,shared,ite_self]
          simp only [Cursor.next,if_neg eq,if_pos shared,Path.mismatch,Option.pure_def,same]
          exact .comparing ⟨back,.done (tail .lt) h.shared⟩
        · simp only [Cursor.next,if_neg eq,if_neg shared,Path.mismatch]
          exact .comparing ⟨back,.active (h.stage (ph:=.order a b) ⟨h.temp,eq⟩ (by simp [Phase.point,Plan.points,shared]))⟩
    | order a b =>
      simp only [Phase.point]
      rw [h.ordered h.temp.1,←picked _ h.temp.2]
      exact .comparing ⟨back,.done (tail _) h.shared⟩
    | advance =>
      simp only [Phase.point]
      rw [h.advance h.temp]
      exact .comparing ⟨back,.active (h.stage (ph:=.increment) h.temp (by simp [Phase.point,Plan.points]))⟩
    | increment =>
      simp only [Phase.point]
      rw [h.bump]
      exact .comparing ⟨back,.active h.increment⟩
    | latch =>
      exact .comparing ⟨back,.active (h.stage (ph:=.test) True.intro (by simp [Phase.point,Plan.points]))⟩

end ViveProofs.Renderer.Views.Scan
