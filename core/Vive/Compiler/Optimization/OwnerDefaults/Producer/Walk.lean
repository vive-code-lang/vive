-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Arriving

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core
variable {g : Checked} {seen : Seen} {ps : Pending} {p : Site} {w : Written} {o : Observed}

def Follows (g : Checked) (n k : Nat) (marks : List Site) (p : Site) :=
  ∃ a, action g n p = some a ∧ Action.Permits k (· ∈ marks) a

/-- All pending and earlier obligations are marked. On every mark
    created by the remaining walk, the current instruction is safe and
    its successor obligations are marked too. -/
structure Coverage (g : Checked) (n k : Nat) (seen : Seen) (ps : Pending) (marks : List Site) : Prop where
  old : ∀ p, Due seen k p → p ∈ marks
  pending : ∀ p, Fresh ps k p → p ∈ marks
  complete : ∀ p ∈ marks, Due seen k p ∨ Follows g n k marks p

structure Success (g : Checked) (n : Nat) (seen : Seen) (ps : Pending) (initial final : Observed) : Prop where
  valid : WellFormed final n
  retained : ∀ i, Needed initial i → Needed final i
  covers : ∀ i, i < n → ¬Needed final i → ∃ marks, Coverage g n i seen ps marks

theorem Success.done (h : WellFormed o n) : Success g n seen [] o o := by
  refine ⟨h,fun _ m => m,fun k _ _ => ⟨outstanding seen k,?_,?_,?_⟩⟩
  · exact fun _ old => outstanding_iff.mpr old
  · simp [Fresh]
  · exact fun _ m => .inl (outstanding_iff.mp m)

theorem Success.revisit (rest : Success g n seen ps o final) (skip : ∀ i, ¬w.contains i → Due seen i p) :
    Success g n seen ((p,w)::ps) o final := by
  refine ⟨rest.valid,rest.retained,?_⟩
  intro k inside clean
  obtain ⟨marks,proof⟩ := rest.covers k inside clean
  refine ⟨marks,proof.old,?_,proof.complete⟩
  intro q mem
  rcases mem.head with ⟨rfl,fresh⟩|fresh
  · exact proof.old _ (skip k fresh)
  · exact proof.pending _ fresh

theorem Success.visit (rest : Success g n (seen.insert p r) (todo ++ ps) updated final)
    (merge : Merged seen p n w r) (step : Transfer g n p r o updated todo) :
    Success g n seen ((p,w)::ps) o final := by
  refine ⟨rest.valid,fun i h => rest.retained i (step.remembered i h),?_⟩
  intro k inside clean
  obtain ⟨marks,proof⟩ := rest.covers k inside clean
  refine ⟨marks,fun q old => proof.old q (merge.carry old),?_,?_⟩
  · intro q mem
    rcases mem.head with ⟨rfl,fresh⟩|fresh
    · exact proof.old _ (Due.now (merge.fresh k fresh))
    · exact proof.pending _ fresh.right
  · intro q h
    rcases proof.complete q h with prev|ok
    · rcases prev.split with old|⟨rfl,fresh⟩
      · exact .inl old
      · obtain ⟨a,hit,edges⟩ := step.flow k inside fresh (fun m => clean (rest.retained k m))
        exact .inr ⟨a,hit,edges.map (fun dest h => proof.pending dest h.left)⟩
    · exact .inr ok

theorem walk_success (idx : Indexed seen n) (ready : Ready ps n) (valid : WellFormed o n)
    (ran : walk g.findProc? n fuel ps seen o = some out) : Success g n seen ps o out := by
  induction fuel generalizing ps seen o with
  | zero =>
    cases ps with
    | nil => cases Option.some.inj ran; exact .done valid
    | cons _ _ => contradiction
  | succ fuel ih =>
    cases ps with
    | nil => cases Option.some.inj ran; exact .done valid
    | cons x ps =>
      rcases x with ⟨p,w⟩
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ready
      simp only [walk] at ran
      cases arrived : arriving seen[p]? w with
      | none =>
        rw [arrived] at ran
        exact (ih idx tail valid ran).revisit (fun _ => skipped idx head arrived)
      | some r =>
        simp only [arrived] at ran
        cases next : expand g.findProc? n p r o with
        | none => rw [next] at ran; contradiction
        | some entry =>
          obtain ⟨updated,todo⟩ := entry
          rw [next] at ran
          have m := merged idx head arrived
          have t := transfer valid m.valid next
          exact (ih (idx.insert m.valid) (List.forall_mem_append.mpr ⟨t.ready,tail⟩) t.valid ran).visit m t

def Protected (g : Checked) (n k : Nat) (p : Site) :=
  ∃ marks : List Site, p ∈ marks ∧ Closed g n k (· ∈ marks)

theorem Protected.safe (h : Protected g n k p) : Safe g n k p :=
  let ⟨xs,here,all⟩ := h
  ⟨(· ∈ xs),here,all⟩

theorem omitted_protected (ok : defaults g.findProc? fuel words p = some rs) :
    Bounded words rs ∧ Separated rs ∧ ∀ k, k < words → ¬Covered rs k → Protected g words k p := by
  unfold defaults at ok
  cases done : walk g.findProc? words fuel [(p,{})] {} {} with
  | none => rw [done] at ok; contradiction
  | some o =>
    rw [done,Option.some_bind] at ok
    have work := walk_success (by simp [Indexed]) (by simp [Ready,Written.Normal.empty]) (by simp [WellFormed]) done
    obtain ⟨bounded,separated,exact_⟩ := ranges_exact work.valid ok
    refine ⟨bounded,separated,?_⟩
    intro k inside skip
    obtain ⟨points,proof⟩ := work.covers k inside (fun h => skip ((exact_ _).mpr ⟨inside,h⟩))
    have mem := proof.pending p ⟨{},List.mem_cons_self,by simp [Written.contains]⟩
    exact ⟨points,mem,fun x m => (proof.complete x m).resolve_left (by simp [Due])⟩

end Vive.Compiler.Optimization.OwnerDefaults.Producer
