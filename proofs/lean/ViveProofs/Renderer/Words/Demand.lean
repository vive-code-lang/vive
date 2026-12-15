-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Traversal
import Vive.Core.Native.WorkerBlocks
import Vive.Core.Typing.Traversal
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

theorem selected (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words).workers) (variant : Optimizer.Workers.WorkerVariant) :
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
theorem execution (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words).workers) (variant : Optimizer.Workers.WorkerVariant)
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

open Emitter.wordStorage (reserve exposes)

private def exposed : Instr → List Nat
  | .step op .. =>
    if exposes op then (Typing.operands op).1.map Prod.snd ++ (Typing.operands op).2 else []
  | _ => []

private theorem reserved (ids : Std.HashSet Nat) (ins : Instr) (i : Nat) :
    (reserve ids ins).contains i ↔ ids.contains i ∨ i ∈ exposed ins := by
  cases ins with
  | step op _ _ => ?_
  | _ => simp [reserve,exposed]
  by_cases holds : exposes op <;> simp only [reserve,exposed,holds,↓reduceIte]
  · unfold SlotUse.fold
    apply Operation.foldOperands_rel op (fun (seen : Std.HashSet Nat) (xs : Typing.Traversal.Indices) =>
      seen.contains i ↔ ids.contains i ∨ i ∈ xs.1.map Prod.snd ++ xs.2)
    · simp
    · intro role k seen xs ih
      simp only [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,ih,List.map_cons,List.cons_append,List.mem_cons]
      simp only [eq_comm,or_comm,or_left_comm,or_assoc]
    · intro k seen xs ih
      cases k
      · exact ih
      · simp only [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,ih,List.mem_append,List.mem_cons]
        simp only [eq_comm,or_comm,or_left_comm,or_assoc]
  · simp

private theorem reservations (xs : List Instr) (ids : Std.HashSet Nat) (i : Nat) :
    (xs.foldl reserve ids).contains i ↔ ids.contains i ∨ i ∈ xs.flatMap exposed := by
  induction xs generalizing ids with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons,ih,reserved,List.flatMap_cons,List.mem_append,or_assoc]

private theorem untouched (extra : List Nat) (mask : Array Bool) (away : i ∉ extra) :
    (extra.foldl (fun slots index => slots.setIfInBounds index true) mask)[i]? = mask[i]? := by
  induction extra generalizing mask with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at away
    rw [List.foldl_cons,ih _ away.2]
    simp [Ne.symm away.1]

/-- Every new narrow home fits on each visit and is absent from every call and loan. -/
private theorem storage_choice {e : Emitter} {i : Nat} :
    e.wordStorage.contains i = e.lowWords.contains i ∨
      i ∈ e.narrowWords ∧ i ∉ e.proc.code.toList.flatMap exposed := by
  unfold Emitter.wordStorage
  split
  · exact .inl rfl
  dsimp only
  split
  · exact .inl rfl
  let extra := (Emitter.wordStorage.accumulators e).filter fun j =>
    e.narrowWords.contains j && !e.lowWords.contains j && !(e.proc.code.foldl reserve {}).contains j
  by_cases hit : i ∈ extra
  · right
    have free := (List.mem_filter.mp hit).2
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at free
    refine ⟨WordNarrow.Selection.contains_iff_mem.mp free.1.1,?_⟩
    intro inFrame
    simp [←Array.foldl_toList,(reservations _ {} _).mpr (.inr inFrame)] at free
  · left
    rw [WordNarrow.Selection.contains]
    dsimp only [Thunk.get]
    rw [untouched extra _ hit,WordNarrow.Selection.contains]
    by_cases empty : e.lowWords.mask.isEmpty
    · have zero : e.lowWords.mask = #[] := Array.isEmpty_iff.mp empty
      by_cases below : i < e.narrowWords.mask.size <;> simp [WordNarrow.Selection.isEmpty,zero,below]
    · simp [WordNarrow.Selection.isEmpty,empty]

/-- Call windows and borrows retain both their addressed operands and their
    dynamic index and length operands at the original carrier width. -/
theorem storage_exposed {e : Emitter} {pc : Nat} (chosen : Chosen e.toProcedure)
    (site : e.proc.code[pc]? = some (.step op yes no)) (held : exposes op)
    (passed : i ∈ (Typing.operands op).1.map Prod.snd ++ (Typing.operands op).2) :
    e.wordStorage.contains i = false := by
  rcases storage_choice (e := e) (i := i) with same | ⟨_,away⟩
  · have stop : WordDemand.reads op = none := by unfold exposes at held; split at held <;> first | rfl | contradiction
    obtain ⟨mask,rules,link⟩ := chosen
    rw [same,link,rules.unhandled site stop]
    simp [WordDemand.narrow]
  · have hit := List.mem_of_getElem? (show e.proc.code.toList[pc]? = some _ by simpa using site)
    exact False.elim (away (List.mem_flatMap.mpr ⟨_,hit,by simpa [exposed,held] using passed⟩))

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
  apply storage_exposed chosen site rfl
  rw [Typing.Traversal.calling]
  simp [passed]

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
