-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Assembly
import ViveProofs.Typing.Producer.Selected

/-! A caller sees the same signature and the same possible refusal when an assembly implementation takes its reference fallback. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

def Opaque (p : Checked) := ∀ q ∈ p.procs, q.decl.isAssembly → q.code.isEmpty

theorem native {d : Proc} (asm : d.isAssembly) : ∃ variants, d.nativeLeaf = some (.assembly variants) := by
  unfold Proc.isAssembly at asm
  split at asm <;> first | contradiction | exact ⟨_,by assumption⟩

theorem unavailable {q : CheckedProc} (asm : q.decl.isAssembly) : ¬body q := by
  obtain ⟨_,leaf⟩ := native asm
  simp [body,leaf]

theorem lowered_opaque (run : lowerKeys p root = .ok g) : Opaque g := by
  obtain ⟨_,_,img,_,_,done,cut⟩ := KeyLower.lowerKeys_build run
  obtain ⟨_,ok⟩ := img.recheck_bodies done
  intro q mem asm
  obtain ⟨a,hit,frame⟩ := cut.worker mem
  have size := produced_code ok hit
  have eq := congrArg CodeShape frame.unhide
  change CodeShape q = CodeShape a at eq
  rw [←eq] at size
  simpa [CodeShape,unavailable asm] using size

private theorem fixedExit (h : Opaque p) (hit : q ∈ p.procs) :
    q.declineAssembly.decl.fixedExit q.declineAssembly.code = q.decl.fixedExit q.code := by
  by_cases assembly : q.decl.isAssembly
  · obtain ⟨_,leaf⟩ := native assembly
    obtain ⟨decl,code⟩ := q.assembly_declined assembly
    rw [decl,code]
    have empty := h _ hit assembly
    simp only [Proc.fixedExit,Proc.withoutRefusal,leaf,empty]
    simp
  rw [q.assembly_kept assembly]

private theorem same (q : CheckedProc) : header q.declineAssembly.decl = header q.decl := by
  by_cases assembly : q.decl.isAssembly
  · obtain ⟨_,leaf⟩ := native assembly
    rw [(q.assembly_declined assembly).1]
    simp [header,Proc.isRegion,leaf]
  rw [q.assembly_kept assembly]

theorem context (h : Opaque p) (q : CheckedProc) :
    Context (env p q.decl plan) (env p.declineAssembly q.decl plan) q.code := by
  have equal (name) : (p.declineAssembly.findProc? name).any (fun q => q.decl.fixedExit q.code) =
      (p.findProc? name).any (fun q => q.decl.fixedExit q.code) := by
    rw [Checked.declined_find]
    cases hit : p.findProc? name
    · rfl
    exact fixedExit h (findDecl?_member hit).1
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro name _
  simp only [env,equal]
  constructor
  · rw [Checked.declined_find]
    cases p.findProc? name <;> simp [same]
  rfl

theorem preserves (valid : CallFrame.validates p plan) : CallFrame.validates p.declineAssembly plan := by
  apply List.all_eq_true.mpr
  intro k mem
  have bound := List.all_eq_true.mp valid k mem
  unfold CallFrame.checks at bound ⊢
  simp only [CallFrame.bodies_eq,Checked.declined_find] at bound ⊢
  cases hit : p.findProc? k.1 <;> rw [hit] at bound
  · contradiction
  rename_i q
  by_cases asm : q.decl.isAssembly
  · obtain ⟨_,leaf⟩ := native asm
    simp [CallFrame.body?,leaf] at bound
  simp only [Option.map,q.assembly_kept asm]
  exact bound

theorem distinct {p : Checked} (names : (p.procs.map (·.decl.name)).Nodup) :
    (p.declineAssembly.procs.map (·.decl.name)).Nodup := by
  simpa only [Checked.declineAssembly,List.map_map,Function.comp_def,CheckedProc.declined_name] using names

end ViveProofs.Execution.Assembly
