-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Positions.Semantics
import ViveProofs.Cost.Liveness.Output

/-! The compiler presents a resolved worker to the lifetime phase.
    The issued procedure gives a coarser visit bound, since release
    insertion only grows the body and preserves the frame width. -/
namespace ViveProofs.Cost.Liveness

open Vive.Core Check
open Vive.Core.Admission (Origin Body)

private theorem targets (w : ControlFlow.Worker d code) : Targets code := by
  rcases w with ⟨_,rfl⟩ | valid
  · simp [Targets]
  · exact fun pc hi => (valid.toGraph.get pc hi).successors

/-- A declaration that reaches resolution has a bounded lifetime solve
    even when later checking fails. -/
theorem resolved (valid : checkDecl p d phase = .ok ())
    (ok : Vive.Core.Admission.resolveBody p scope methods d = .ok b) :
    Accounted (input callees quiet b.decl b.code) :=
  from_code (targets (ControlFlow.resolution_worker valid ok))

private theorem growth {b : Body} (w : ControlFlow.Worker b.decl b.code) (o : Origin) :
    b.code.size ≤ (o.candidate b).code.size := by
  rcases w with ⟨_,empty⟩ | normal
  · rw [empty]; exact Nat.zero_le _
  by_cases done : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp only [Origin.candidate,Body.elaborate,if_pos done]; exact Nat.le_refl _
  simp only [Origin.candidate,Body.elaborate,if_neg done]
  exact (ControlFlow.Lifetime.elaborated normal).2.1

private theorem width (o : Origin) (b : Body) (frame : o.Frame q (o.candidate b)) :
    b.decl.slots.length = q.decl.slots.length := by
  have kept : (o.candidate b).decl.slots = b.decl.slots := by
    unfold Origin.candidate Body.elaborate
    by_cases leaf : b.decl.nativeLeaf.isSome || b.decl.isMethod
    · simp only [if_pos leaf]
    simp only [if_neg leaf]
    unfold LoanLiveness.elaborate
    split <;> rfl
  have size := congrArg (fun d : Proc => d.slots.length) frame.decl
  have length (d : Proc) : (Vive.Core.Admission.beforePromising d).slots.length = d.slots.length := by
    simp [Vive.Core.Admission.beforePromising,Proc.slots]
  simpa only [length,kept] using size.symm

structure Issued (o : Origin) (q : CheckedProc) (b : Body) : Prop where
  output : Release.Output (incoming o b) (layout o b) q.code
  history : Accounted (incoming o b)
  sites : b.code.size ≤ q.code.size
  entry : 0 < q.code.size → 0 < b.code.size
  width : (incoming o b).width = q.decl.slots.length
  transfers : (incoming o b).transfers ≤ q.code.size + q.decl.slots.length * (q.code.size * 2)

theorem issued {o : Origin} (accepted : o.Produces p concrete excluded out) (local_ : d ∈ o.source.procs)
    (ok : Vive.Core.Admission.resolveBody o.source o.scope o.raw.methods d = .ok b)
    (frame : o.Frame q (o.candidate b)) : Issued o q b := by
  let a := incoming o b
  have valid := (local_decl (declaration_local accepted.declarations local_)).1
  have source := ControlFlow.resolution_worker valid ok
  have sites := (ControlFlow.same_count frame).symm ▸ growth source o
  have slots : a.width = q.decl.slots.length := initial_width.trans (width o b frame)
  have entry_ (present : 0 < q.code.size) : 0 < b.code.size := by
    rcases source with ⟨header,_⟩ | aligned
    · rw [ControlFlow.same_count frame] at present
      simpa only [Origin.candidate,Body.elaborate,if_pos header] using present
    exact aligned.entry
  refine ⟨Release.installed source frame,resolved valid ok,sites,entry_,slots,Nat.le_trans (a.problem.limit_le a.population) ?_⟩
  have count : a.population ≤ q.decl.slots.length := slots ▸ Bits.count_le a.width a.tracked
  exact Nat.add_le_add sites (Nat.mul_le_mul count (Nat.mul_le_mul_right _ sites))

theorem Issued.positions {o : Origin} {q : CheckedProc} {b : Body} (h : Issued o q b) (active : 0 < q.code.size) :
    Positions.Applied (incoming o b) := by
  obtain ⟨_,_,budget⟩ := h.history
  exact Positions.applied budget.ready (h.entry active)

end ViveProofs.Cost.Liveness
