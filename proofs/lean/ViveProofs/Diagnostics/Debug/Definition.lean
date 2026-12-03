-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private theorem collect {α : Type} {f : α → Array String → Result (ForInStep (Array String))}
    {rows : List α} (rel : α → String → Prop) (done : forIn rows initial f = .ok final)
    (emit : ∀ x (acc : Array String) next, f x acc = .ok next → ∃ added, next = .yield added ∧
      (∀ text ∈ acc, text ∈ added) ∧ ∃ text ∈ added, rel x text) :
    (∀ text ∈ initial, text ∈ final) ∧ ∀ x ∈ rows, ∃ text ∈ final, rel x text := by
  induction rows generalizing initial with
  | nil => cases done; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨_,first,tail⟩ := Result.bind_ok done
    obtain ⟨s,rfl,kept,v,mem,part⟩ := emit _ _ _ first
    obtain ⟨prior,rest⟩ := ih tail
    exact ⟨fun t used => prior _ (kept _ used),List.forall_mem_cons.mpr ⟨⟨v,prior v mem,part⟩,rest⟩⟩

def Produces (w : WorkerPlan) (table : LinearByteFold.ReadTable) (code : List (Instr × Nat)) (sites : List Parallel.Site)
    (plans : List (List Nat)) (selected : SelectedFrame w.proc w.storedWords) (unit : String) :=
  ∃ signature entry text, (variantFrame selected.variant w.toEmitter).emitBody table code sites plans selected signature entry =
    .ok text ∧ Includes text unit

theorem Produces.larger (prod : Produces w table code sites plans selected unit) (more : Includes unit whole) :
    Produces w table code sites plans selected whole := by
  obtain ⟨sig,entry,s,run,sub⟩ := prod
  exact ⟨sig,entry,s,run,sub.trans more⟩

theorem variant {w : WorkerPlan} {selected : SelectedFrame w.proc w.storedWords}
    (done : w.emitWorker table prototype code sites region = .ok unit) (member : selected ∈ w.bodies) :
    ∃ plans, w.toEmitter.cleanups code = .ok plans ∧ Produces w table code sites plans selected unit := by
  unfold WorkerPlan.emitWorker at done
  obtain ⟨plans,clean,done⟩ := Result.bind_ok done
  obtain ⟨rows,loop,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  have traits := collect (Produces w table code sites plans) loop
  suffices ∀ x ∈ w.bodies, ∃ txt ∈ rows, Produces w table code sites plans x txt by
    obtain ⟨text,hit,spec⟩ := this _ member
    exact ⟨plans,clean,spec.larger (joined (by simpa using hit) _)⟩
  apply And.right (traits ?_)
  intro x acc next step
  obtain ⟨text,emit,step⟩ := Result.bind_ok step
  have known : Produces w table code sites plans x text := ⟨_,_,text,emit,Includes.refl _⟩
  let part := if x.variant == .finite then "#if " ++ Native.Instructions.finiteFmaTarget ++ "\n" ++ text ++ "\n#endif" else text
  have havePart : Produces w table code sites plans x part := by
    unfold part
    split
    · exact known.larger (((Includes.refl _).before _).after _)
    · exact known
  dsimp only at step
  split at step <;> cases Except.ok.inj step
  all_goals refine ⟨_,rfl,by simp_all,part,?_,havePart⟩
  all_goals simp [part]

def adjusted (w : WorkerPlan) : WorkerPlan :=
  {w with discardedDivResults := SlotUse.discardedDivResults w.proc}

/-- Stepping mode selects the instruction body for every ordinary
    worker. A banked worker can append an activation wrapper. -/
theorem worker {w : WorkerPlan} {selected : SelectedFrame w.proc w.storedWords}
    (leaf : w.proc.decl.nativeLeaf = none) (stepping : w.debugInfo.any (·.stepping) = true)
    (done : w.emit table prototype sites = .ok unit) (member : selected ∈ w.bodies) :
    ∃ code plans, w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
      Produces (adjusted w) table code sites plans selected unit := by
  unfold WorkerPlan.emit at done
  simp only [leaf,Proc.foreignSymbol,stepping,Bool.not_true,Bool.false_eq_true,ite_false,pure_bind] at done
  obtain ⟨code,ran,done⟩ := Result.bind_ok done
  obtain ⟨body,emitted,done⟩ := Result.bind_ok done
  obtain ⟨plans,clean,production⟩ := variant (w := adjusted w) emitted member
  refine ⟨code,plans,ran,clean,production.larger ?_⟩
  cases Except.ok.inj done
  cases w.frames.privateBanks[w.proc.decl.name]? with
  | none => exact Includes.refl _
  | some n =>
    change Includes body (body ++ "\n\n" ++ _)
    exact ((Includes.refl _).after _).after _

end ViveProofs.Diagnostics.Debug.Definition
