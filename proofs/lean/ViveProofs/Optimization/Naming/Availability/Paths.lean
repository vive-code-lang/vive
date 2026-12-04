-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Inventory
import ViveProofs.Optimization.Naming.Predecessors
import ViveProofs.Typing.Allocation

/-! Transport occupancy along actual predecessor arcs, including preflight refusal as a separate edge. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Allocation (canTakeFailure_eq)

private def basic (ins : Vive.Core.Instr) := ins.edges Exit.success fun _ ok => Calls.side ok
private def extra : Vive.Core.Instr → List (Nat × Exit)
  | .step (.call _ _ _ (_ :: _)) _ n => [(n,.preflight)]
  | _ => []

private theorem edges (ins : Vive.Core.Instr) : SSA.successors ins = basic ins ++ extra ins := by
  unfold SSA.successors extra
  dsimp only
  split <;> first | rfl | skip
  split
  · rename_i contra
    exact (contra _ _ _ _ _ _ _ rfl).elim
  rw [List.append_nil]
  rfl

private theorem extra_eq (r : ReadMap) (op : Vive.Core.Op) : extra (.step (r.operation op) y n) = extra (.step op y n) := by
  cases op <;> try rfl
  case destination s | object s | bank s | protocol s | host s => cases s <;> rfl
  case call name ts args ws =>
    rw [r.call]
    cases ws <;> rfl

theorem successors_eq (r : ReadMap) (ins : Vive.Core.Instr) :
    SSA.successors (r.instruction ins) = SSA.successors ins := by
  have same : basic (r.instruction ins) = basic ins := by
    cases ins <;> simp [ReadMap.instruction,basic,Vive.Core.Instr.edges,canTakeFailure_eq]
  rw [edges,edges,same]
  cases ins <;> simp [ReadMap.instruction,extra_eq]

theorem member_success : (y,Exit.success) ∈ SSA.successors (.step op y n) := by
  rw [edges]; exact List.mem_append_left _ List.mem_cons_self

theorem member_refusal (h : refuses g pc pt op) : (n,Exit.refusal) ∈ SSA.successors (.step op y n) := by
  have may := (Bool.and_eq_true_iff.mp h).1
  have fails : op.canTakeFailure := by
    unfold Proc.mayRefuse at may
    split at may <;> first | rfl | assumption
  rw [edges]
  simp [basic,Vive.Core.Instr.edges,fails,Calls.side]

theorem member_preflight (h : ws ≠ []) : (n,Exit.preflight) ∈ SSA.successors (.step (.call name ts args ws) y n) := by
  cases ws <;> first | contradiction | simp [edges,extra]

theorem enters {d : Proc} {code : Array Vive.Core.Instr} {pc : Nat}
    (visited : ProcFlow.Visited code pc) (hit : code[pc]? = some ins) (inside : k < code.size)
    (edge : (k,b) ∈ SSA.successors ins) : (Dynamic.edges (cfg d code calls)).enters k (.from pc b) := by
  have hi := (Array.getElem?_eq_some_iff.mp hit).1
  refine ⟨by rwa [count],(predecessors code inside).mpr (.inr ⟨pc,hi,b,?_,rfl⟩)⟩
  simpa [outputs,reaches visited hi,getElem!_def,hit] using edge

abbrev Cache (g : Env) (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) (pc : Nat) (f : Frame) :=
  Dynamic.Holds (Dynamic.model d code calls (fun _ => [])) (labels g code) pc (mark f)

structure Valid (g : Env) (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) (pc : Nat) (f : Frame) : Prop where
  windows : Windows g f
  cache : Cache g d code calls pc f

variable {g : Env} {d : Proc} {code : Array Vive.Core.Instr} {calls : Signatures}

theorem Valid.start (inside : 0 < code.size) :
    Valid (env p d plan) d code calls 0 (entry (env p d plan)) := by
  refine ⟨Windows.entry _,?_⟩
  have arc : (Dynamic.edges (cfg d code calls)).enters 0 .entry :=
    ⟨by rwa [count],(predecessors code inside).mpr (.inl ⟨rfl,rfl⟩)⟩
  unfold Cache
  rw [initial d code calls (fun _ => []),←initially (env p d plan) code]
  exact Dynamic.Holds.initial (configuration_indexed ..) arc ⟨_,.entry arc⟩

theorem Valid.join (h : Valid g d code calls pc a) (j : Valid g d code calls pc b)
    (left : Check.MergeableFrame slots a) (right : Check.MergeableFrame slots b)
    (merge : Check.joinLive slots a b = .ok out) : Valid g d code calls pc (out.getD a) := by
  refine ⟨h.windows.join left.1 merge,?_⟩
  unfold Cache
  rw [joined merge left right]
  exact Dynamic.Holds.join (fun x => Bool.and_self x) h.cache j.cache

theorem Valid.retire (h : Valid g d code calls pc f) (op : Vive.Core.Op) :
    Valid g d code calls pc (Typing.retire g f op) := by
  obtain ⟨w,eq⟩ := h.windows.retire op
  refine ⟨w,?_⟩
  unfold Cache
  rw [eq]
  exact h.cache

theorem Valid.send (h : Valid g d code calls pc f) (new_ : Windows g t)
    (arc : (Dynamic.edges (cfg d code calls)).enters k (.from pc b))
    (commit : Dynamic.Advances (cfg d code calls) (labels g code) pc b (mark f) (mark t)) :
    Valid g d code calls k t := by
  have cache : Dynamic.Holds (Dynamic.model d code calls (fun _ => [])) (labels g code) pc (mark f) := h.cache
  obtain ⟨_,ok,hit⟩ := h.cache
  obtain ⟨m,live⟩ := (ok hit).1
  exact ⟨new_,cache.advance (configuration_indexed ..) arc ⟨m+1,live.next arc⟩ commit⟩

end ViveProofs.Optimization.Naming.Availability
