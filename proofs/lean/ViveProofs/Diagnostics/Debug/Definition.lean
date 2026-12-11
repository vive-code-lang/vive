-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.Diagnostics.Debug.Worker

/-! VC-018. Recover every variant's actual function from a rendered
    worker, including target guards and the bank adapter. -/
namespace ViveProofs.Diagnostics.Debug.Definition
open Vive.Core Native
open Optimizer.Workers (SelectedFrame)
open Rendering

def Includes (part whole : String) := ∃ before after, whole = before ++ part ++ after

theorem Includes.refl (s : String) : Includes s s := ⟨"","",by simp⟩

theorem Includes.before (h : Includes part whole) (header : String) : Includes part (header ++ whole) := by
  obtain ⟨pre,post,rfl⟩ := h
  exact ⟨header++pre,post,by simp [String.append_assoc]⟩

theorem Includes.after (h : Includes part whole) (foot : String) : Includes part (whole ++ foot) := by
  obtain ⟨pre,post,rfl⟩ := h
  exact ⟨pre,post++foot,by simp [String.append_assoc]⟩

theorem Includes.trans (inside : Includes x y) (outer : Includes y z) : Includes x z := by
  obtain ⟨pre,post,rfl⟩ := outer
  exact (inside.before pre).after post

theorem Includes.displayed (h : Includes part whole) (shown : Displayed uses marker block part) :
    Displayed uses marker block whole := by
  obtain ⟨pre,post,rfl⟩ := h
  exact (shown.prepend pre).append post

theorem joined (h : item ∈ rows) (sep : String) : Includes item (String.intercalate sep rows) := by
  induction rows with
  | nil => contradiction
  | cons a xs ih =>
    by_cases last : xs = []
    · subst xs; cases List.mem_singleton.mp h; apply Includes.refl
    rw [Text.intercalate_cons sep a xs last]
    rcases List.mem_cons.mp h with rfl|later
    · exact ((Includes.refl _).after _).after _
    · exact (ih later).before _

def Produces (w : WorkerPlan) (table : TableReader) (code : List (Instr × Nat)) (sites : List Parallel.Site)
    (plans : List (List Nat)) (selected : SelectedFrame w.proc w.storedWords) (unit : String) :=
  ∃ signature entry text, (variantFrame selected.variant w.toEmitter).emitBody table code sites plans selected signature entry =
    .ok text ∧ Includes text unit

theorem Produces.larger (prod : Produces w table code sites plans selected unit) (more : Includes unit whole) :
    Produces w table code sites plans selected whole := by
  obtain ⟨sig,entry,s,run,sub⟩ := prod
  exact ⟨sig,entry,s,run,sub.trans more⟩

theorem variants {w : WorkerPlan} (done : w.emitWorker table prototype code sites region = .ok unit) :
    ∃ plans, w.toEmitter.cleanups code = .ok plans ∧ ∀ selected ∈ w.bodies, Produces w table code sites plans selected unit := by
  unfold WorkerPlan.emitWorker at done
  obtain ⟨plans,clean,done⟩ := Result.bind_ok done
  obtain ⟨rows,loop,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  refine ⟨plans,clean,?_⟩
  intro selected member
  obtain ⟨chunk,hit,run⟩ := Result.mapM_keeps loop member
  obtain ⟨text,emit,run⟩ := Result.bind_ok run
  have known : Produces w table code sites plans selected text := ⟨_,_,text,emit,Includes.refl _⟩
  have wrapped : Includes text chunk := by
    cases Except.ok.inj run
    split
    · exact ((Includes.refl _).before _).after _
    · exact ((Includes.refl _).after _).after _
    · exact Includes.refl _
  exact (known.larger wrapped).larger (joined (List.mem_append_right _ hit) _)

theorem variant {w : WorkerPlan} {selected : SelectedFrame w.proc w.storedWords}
    (done : w.emitWorker table prototype code sites region = .ok unit) (member : selected ∈ w.bodies) :
    ∃ plans, w.toEmitter.cleanups code = .ok plans ∧ Produces w table code sites plans selected unit := by
  obtain ⟨ps,clean,all⟩ := variants done
  exact ⟨ps,clean,all _ member⟩

def adjusted (w : WorkerPlan) : WorkerPlan :=
  {w with discardedDivResults := SlotUse.discardedDivResults w.proc}

/-- A direct edit of an item in a resident container can replace
    the whole ordinary body when stepping is disabled. -/
def Resident (w : WorkerPlan) (sig text : String) :=
  w.debugInfo.any (·.stepping) = false ∧ ∃ raw,
    w.toEmitter.residentBody? sig = .ok (some raw) ∧ text = w.toEmitter.sourceHelper raw

def Instructions (w : WorkerPlan) (table : TableReader) (sites : List Parallel.Site) (text : String) :=
  ∃ code plans, w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
    ∀ selected ∈ w.bodies, Produces (adjusted w) table code sites plans selected text

theorem noChoice {e : Emitter} (enabled : e.debugInfo.isSome) :
    e.linkedChoice? prototype direct = none := by
  simp [Emitter.linkedChoice?, enabled]

private theorem instructionBodies {w : WorkerPlan}
    (done : w.emitInstructions table prototype sites = .ok unit) :
    Instructions w table sites unit := by
  unfold WorkerPlan.emitInstructions at done
  obtain ⟨code,ran,done⟩ := Result.bind_ok done
  obtain ⟨body,emitted,done⟩ := Result.bind_ok done
  obtain ⟨plans,clean,all⟩ := variants (w := adjusted w) emitted
  refine ⟨code,plans,ran,clean,?_⟩
  intro frame used
  refine (all _ used).larger ?_
  cases Except.ok.inj done
  cases w.frames.privateBanks[w.proc.decl.name]? with
  | none => exact Includes.refl _
  | some n =>
    change Includes body (body ++ "\n\n" ++ _)
    exact ((Includes.refl _).after _).after _

theorem ordinary {w : WorkerPlan} (leaf : w.proc.decl.nativeLeaf = none)
    (skip : w.toEmitter.linkedChoice? prototype direct = none)
    (done : w.emit table prototype sites direct = .ok unit) :
    Resident w prototype unit ∨ Instructions w table sites unit := by
  unfold WorkerPlan.emit at done
  simp only [leaf,skip,pure_bind] at done
  let enabled := w.debugInfo.any (·.stepping)
  cases active : enabled <;> unfold enabled at active <;>
    simp only [active,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at done
  case' false =>
    obtain ⟨opt,shortcut,done⟩ := Result.bind_ok done
    cases opt
    case some raw => exact .inl ⟨active,raw,shortcut,(Except.ok.inj done).symm⟩
  all_goals exact .inr (instructionBodies done)

/-- Stepping mode selects the instruction body for every ordinary
    worker. A banked worker can append an activation wrapper. -/
theorem worker {w : WorkerPlan} {selected : SelectedFrame w.proc w.storedWords}
    (leaf : w.proc.decl.nativeLeaf = none) (stepping : w.debugInfo.any (·.stepping) = true)
    (done : w.emit table prototype sites = .ok unit) (member : selected ∈ w.bodies) :
    ∃ code plans, w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
      Produces (adjusted w) table code sites plans selected unit := by
  have active : w.debugInfo.isSome := by cases h : w.debugInfo <;> simp_all
  rcases ordinary leaf (noChoice active) done with ⟨no,_⟩|⟨code,plans,ran,clean,production⟩
  · simp [stepping] at no
  · exact ⟨code,plans,ran,clean,production _ member⟩

end ViveProofs.Diagnostics.Debug.Definition
