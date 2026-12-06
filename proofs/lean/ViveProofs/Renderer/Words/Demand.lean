-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Step
import ViveProofs.Renderer.Words.Demand.Product
import ViveProofs.Renderer.Words.Demand.History

/-! 
# Demand of physical word homes

`selected` relates every emitted worker variant to the source
analyses that choose its physical storage. `execution` follows a
reference history with the low-word projection applied after every
instruction. `Law.restore` recovers the same values in all actuals on
both call exits, including repeated mutable homes. `step` and
`product` derive the operand values needed by the scalar C reader
from the physical word frame, with frame preservation on separate
live homes. The product proof handles both orders and swapped inputs.
 -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Native Reference
open WordDemand (project)
open Vive.Analysis (Visit)

theorem selected (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words kernels).workers) (variant : Optimizer.Workers.WorkerVariant) :
    let e := variantFrame variant w.toEmitter
    Chosen e.toProcedure ∧ Width.Scoped l.graph e.toProcedure := by
  unfold Lowering.planWorkers at member
  obtain ⟨plan,inner,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame_,hit,eq⟩ := Optimizer.Workers.select_member inner
  change Chosen plan.toProcedure ∧ Width.Scoped l.graph plan.toProcedure
  rw [eq]
  exact ⟨prepared ran hit,Width.prepared ran hit⟩

/-- In every selected worker variant, the frame formed with the
    declared argument count starts the stored execution at the same
    entry. At every reached PC the projected state preserves all
    caller-visible formals. Each step retains its operation's status
    and memory by Law.step. -/
theorem execution (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words kernels).workers) (variant : Optimizer.Workers.WorkerVariant)
    (arity : args.size = w.proc.decl.args.length)
    (visit : Visit (RawStep w.proc mode) (entrySlots w.proc args) pc slots) :
    ∃ mask, Match (variantFrame variant w.toEmitter) mask ∧
      Visit (StoredStep mask w.proc mode) (entrySlots w.proc args) pc (project mask slots) ∧
      ∀ i < w.proc.decl.args.length, (project mask slots)[i]? = slots[i]? := by
  obtain ⟨m,link⟩ := (selected ran member variant).1
  have law : Law w.proc w.storedWords m := link.1
  have stored := law.history visit
  rw [law.entry arity] at stored
  exact ⟨m,link,stored,fun _ h => law.returned h⟩

/-- A new 32-bit home must have a bound at every visit and never be a
    call argument. Existing demand-based homes are retained. -/
private theorem storage_choice {e : Emitter} {i : Nat} :
    e.wordStorage.contains i = e.lowWords.contains i ∨
      i ∈ e.narrowWords ∧ i ∉ e.proc.code.toList.flatMap Emitter.wordStorage.actuals := by
  unfold Emitter.wordStorage
  split
  · exact .inl rfl
  dsimp only
  split
  · exact .inl rfl
  simp only [Std.HashSet.contains_insertMany_list]
  let extra := e.narrowWords.filter fun j =>
    (Emitter.wordStorage.accumulators e).contains j && !(Std.HashSet.ofList (e.proc.code.toList.flatMap Emitter.wordStorage.actuals)).contains j
  change (e.lowWords.contains i || extra.contains i) = _ ∨ _
  by_cases hit : i ∈ extra
  · right
    obtain ⟨mark,ok⟩ := List.mem_filter.mp hit
    exact ⟨mark,by simpa [Std.HashSet.contains_ofList] using (Bool.and_eq_true_iff.mp ok).2⟩
  · left
    simp [hit]

/-- At every reached instruction the extra narrowing stores the same
    value as the checked projection. This includes both call exits. -/
theorem storage_value {mask : WordDemand.Mask} (link : Match e mask) (fits : Width.Bounds e pc slots)
    (read : readArg slots (.reg i) = .ok v) :
    Width.kept (e.wordStorage.contains i) v = (WordDemand.stored mask i v).toNat := by
  rw [bits link]
  rcases storage_choice (e := e) (i := i) with same | ⟨hit,_⟩
  · rw [same]
  · have fit := fits.literals i hit v read
    simp [Width.kept,Nat.mod_eq_of_lt fit]

theorem storage_formal {e : Emitter} (chosen : Chosen e.toProcedure) (bounded : Width.Scoped graph e.toProcedure)
    (formal : i < e.proc.decl.args.length) : e.wordStorage.contains i = false := by
  rcases storage_choice (e := e) (i := i) with same | ⟨hit,_⟩
  · exact same.trans (chosen.formal formal)
  · exact False.elim (Nat.not_lt.mpr (WordNarrow.selected_local (bounded i hit).1) formal)

theorem storage_actual {e : Emitter} {pc : Nat} (chosen : Chosen e.toProcedure)
    (site : e.proc.code[pc]? = some (.step (.call name ts args ws) yes no))
    (passed : i ∈ args) : e.wordStorage.contains i = false := by
  rcases storage_choice (e := e) (i := i) with same | ⟨_,away⟩
  · exact same.trans (chosen.caller site i)
  · have hit := List.mem_of_getElem? (show e.proc.code.toList[pc]? = some _ by simpa using site)
    exact False.elim (away (List.mem_flatMap.mpr ⟨_,hit,passed⟩))

/-- Materializing the narrower declarations leaves the demand-projected
    frame unchanged at every reached PC, including after a refusing call. -/
theorem storage_frame {mask : WordDemand.Mask} (link : Match e mask)
    (bounds : Width.Scoped graph e.toProcedure)
    (reach : Reachable graph policy root argv mem e.proc pc slots)
    (member : root ∈ graph.procs) (arity : argv.size = root.decl.args.length) :
    project (slots.mapIdx fun i _ => e.wordStorage.contains i) slots = project mask slots := by
  apply Array.ext_getElem?
  intro i
  simp only [project, Array.getElem?_mapIdx]
  cases hit : slots[i]? with
  | none => rfl
  | some cell =>
    cases cell with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case word x =>
        have seen : readArg slots (.reg i) = .ok x := by simp [readArg,liveAt,hit,bind,Except.bind,pure,Except.pure]
        have eq := storage_value link (Width.bounds bounds reach member arity) seen
        apply congrArg (fun n => some (some (Value.word n)))
        apply UInt64.toNat_inj.mp
        rw [← eq]
        simp only [WordDemand.stored,WordDemand.narrow,Array.getElem?_mapIdx,hit,Option.map,Option.getD,Width.kept]
        split <;> simp

end ViveProofs.Renderer.Words.Demand
