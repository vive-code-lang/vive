-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Geometry

/-! SSA operand allocation preserves every joined dispatch, its whole-argument worker arms and all outside-predecessor checks. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Allocation (Allocates)
open Parallel

variable {pc : Nat}

structure Layout (q r : CheckedProc) : Prop where
  code : Allocates q.code r.code
  body : q.decl.body = r.decl.body

theorem Layout.gate (map_ : Layout q r) (hit : q.code[pc]? = some (.step .joinStart y n)) :
    r.code[pc]? = some (.step .joinStart y n) := by
  obtain ⟨view,eq⟩ := map_.code pc
  rw [eq,hit]; rfl

private theorem forbidden (view : ReadMap) (ins : Instr) (s : Site) (pc : Nat) :
    s.forbidden (view.instruction ins,pc) = s.forbidden (ins,pc) := by cases ins <;> rfl

private def Outside (q : CheckedProc) (s : Site) := ∃ (pc : Nat) (ins : Instr), q.code[pc]? = some ins ∧ s.forbidden (ins,pc)

private theorem outside_iff (q : CheckedProc) (s : Site) : outside q s ↔ Outside q s := by
  unfold outside
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨ins,pc⟩,mem,use_⟩
    exact ⟨pc,ins,by simpa using List.mem_zipIdx_iff_getElem?.mp mem,use_⟩
  rintro ⟨pc,ins,mem,use_⟩
  exact ⟨(ins,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using mem),use_⟩

theorem Layout.outside (map_ : Layout q r) (s : Site) : Parallel.outside r s = Parallel.outside q s := by
  have agree : Parallel.outside r s ↔ Parallel.outside q s := by
    rw [outside_iff,outside_iff]
    constructor
    · rintro ⟨pc,ins,yes,taken⟩
      obtain ⟨view,eq⟩ := map_.code pc
      rw [eq] at yes
      obtain ⟨op,hit,rfl⟩ := Option.map_eq_some'.mp yes
      exact ⟨pc,op,hit,(forbidden view op s pc) ▸ taken⟩
    rintro ⟨pc,ins,yes,taken⟩
    obtain ⟨view,eq⟩ := map_.code pc
    exact ⟨pc,view.instruction ins,by rw [eq,yes]; rfl,by rw [forbidden]; exact taken⟩
  cases a : Parallel.outside r s <;> cases b : Parallel.outside q s <;> simp_all

theorem Layout.arm (map_ : Layout q r) (pc : Nat) : callAt r pc = callAt q pc := by
  obtain ⟨view,eq⟩ := map_.code pc
  unfold callAt
  rw [eq]
  cases q.code[pc]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    rename_i op y z
    cases op <;> try rfl
    case call n ts args ws =>
      have eq' := @Allocation.map_call n ts args ws view
      rw [show Option.map view.instruction (some (.step (.call n ts args ws) y z)) =
        some (.step (view.operation (.call n ts args ws)) y z) from rfl,eq']
      cases ws <;> rfl
    case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
    all_goals simp [ReadMap.instruction,ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]

theorem Layout.site (map_ : Layout q r) (hit : q.code[pc]? = some (.step .joinStart y n)) :
    Parallel.site r pc = Parallel.site q pc := by
  have before := map_.gate hit
  unfold Parallel.site
  simp only [before,hit,map_.arm,←map_.body,map_.outside]

theorem Layout.gates (map_ : Layout q r) (valid : Gates r) : Gates q := by
  intro pc y n hit
  obtain ⟨s,known⟩ := valid (map_.gate hit)
  exact ⟨s,(map_.site hit).symm.trans known⟩

end ViveProofs.Typing.Producer.Protocol
