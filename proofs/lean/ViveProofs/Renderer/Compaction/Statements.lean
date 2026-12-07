-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Compaction.Agreement

/-! Recover the ordinary instruction of each prepared variant and apply
the cursor simulation to its parsed operands, guards and branch labels. -/
namespace ViveProofs.Renderer.Compaction
open Vive Core Core.Native Core.Reference C.Compaction
open Vive.Compiler.Optimization.Compaction
open Optimizer.Workers (WorkerVariant)
variable {l : Lowering} {f : Optimizer.Workers.Frame} {site : Site} {e : Emitter} {w : WorkerPlan}

private theorem member (found : f ∈ l.workerFrames)
    (hit : f.proc.code[pc]? = some (.step site.request.op site.yes site.no)) :
    (f,pc,site) ∈ occurrences l := by
  refine List.mem_flatMap.mpr ⟨_,found,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  refine List.mem_filterMap.mpr ⟨(IR.Instruction.step site.request.op site.yes site.no,pc),
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),?_⟩
  simp [Site.ofInstr,Request.ofOp_eq_iff.mpr (Eq.refl site.request.op)]

theorem census (ok : verify l = .ok n) : (occurrences l).length = n ∧
    ∀ row ∈ occurrences l, Site.agreed (l.emitter row.1) row.2 := by
  unfold verify at ok
  dsimp only at ok
  generalize absence : List.find? _ _ = problem at ok
  cases problem
  · cases ok
    exact ⟨rfl,fun row seen => by simpa using List.find?_eq_none.mp absence row seen⟩
  · contradiction

private theorem finite (e : Emitter) (row caller) :
    Site.agreed {e with finiteRow := row, finiteCaller := caller} (pc,site) = Site.agreed e (pc,site) := by
  obtain ⟨⟨kind,_,_⟩,_,_⟩ := site
  cases kind <;> rfl

private theorem selected (choice : w ∈ (l.planWorkers reader kernels).workers) :
    ∃ f ∈ l.workerFrames, w.toProcedure = f.toProcedure ∧
      Site.agreed w.toEmitter (pc,site) = Site.agreed (l.emitter f) (pc,site) := by
  obtain ⟨plan,fromPlan,rfl⟩ := List.mem_map.mp choice
  obtain ⟨ready,fromFrame,h⟩ := List.mem_map.mp fromPlan
  obtain ⟨frame,mem,k⟩ := List.mem_map.mp fromFrame
  subst plan
  subst ready
  refine ⟨frame,mem,rfl,?_⟩
  exact finite (l.emitter frame) _ _

def Parsed (e : Emitter) (site : Site) (pc : Nat) (stmt : C.Statement) (b : Block) :=
  C.Compaction.read (C.Statement.renderLines [stmt]) = some b ∧ site.expected e pc = some b

private theorem mode (v : WorkerVariant) (agreed : Site.agreed e (pc,site)) :
    site.valid (variantFrame v e) pc := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp agreed
  cases v with
  | checked => exact k
  | ordinary | range | full | finite => exact h

private theorem independent :
    Instructions.emitOp e plans pc site.request.op site.yes site.no body gate fp win =
      Instructions.emitOp e [] pc site.request.op site.yes site.no .ordinary := by
  obtain ⟨⟨kind,_,_⟩,_,_⟩ := site
  cases kind <;> rfl

theorem statement (ok : verify l = .ok n) (choice : w ∈ (l.planWorkers reader kernels).workers)
    (hit : w.proc.code[pc]? = some (.step site.request.op site.yes site.no)) :
    ∃ stmt b, Instructions.emitOp (variantFrame v w.toEmitter) plans pc site.request.op site.yes site.no body gate fp win = .ok stmt ∧
      Parsed (variantFrame v w.toEmitter) site pc stmt b := by
  obtain ⟨f,found,eq,output⟩ := selected (site := site) (pc := pc) choice
  have same : w.proc = f.proc := congrArg (·.proc) eq
  have agreed : Site.agreed w.toEmitter (pc,site) := by
    rw [output]
    exact (census ok).2 (f,pc,site) (member found (same ▸ hit))
  have valid := mode v agreed
  let e := variantFrame v w.toEmitter
  change (site.expected e pc).any (fun b => decide (site.parsed e pc = some b)) = true at valid
  cases seen : site.expected e pc with
  | none => rw [seen] at valid; contradiction
  | some b =>
    rw [seen] at valid
    have parsed : site.parsed e pc = some b := of_decide_eq_true valid
    obtain ⟨stmt,src,matches_⟩ := Option.bind_eq_some.mp parsed
    rw [independent]
    refine ⟨stmt,b,?_,matches_,seen⟩
    unfold Site.statement at src
    cases h : Instructions.emitOp e [] pc site.request.op site.yes site.no .ordinary <;> rw [h] at src <;> cases src
    rfl

theorem Parsed.step (lowered : Lowering.prepare graph entry names observe fresh boundary layout inputs opts policy separate imports abi = .ok l)
    (choice : w ∈ (l.planWorkers reader kernels).workers)
    (parsed : Parsed (variantFrame v w.toEmitter) site pc stmt b)
    (reach : Reachable l.graph pol root args initial w.proc pc slots)
    (inside : root ∈ l.graph.procs) (size : args.size = root.decl.args.length)
    (read : site.request.inputs slots = .ok (cap,call)) (argsFit : Arguments cap inp call) :
    Operands (variantFrame v w.toEmitter) pc site.request b.toTransfer ∧
      Corresponds site b slots mem pol cap inp call := by
  obtain ⟨f,found,eq,_⟩ := selected (site := site) (pc := pc) choice
  have plan : Optimizer.CursorPlan l.graph w.toProcedure := eq ▸ prepared lowered found
  exact ⟨(operands parsed.2).1,agreement parsed.2 plan reach inside size read argsFit⟩

end ViveProofs.Renderer.Compaction
