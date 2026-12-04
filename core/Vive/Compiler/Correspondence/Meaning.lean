-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization
import Vive.Core.Result.Lists

/-! The meaning assembled from an admitted instance resolves every call
    to a concrete worker and expands every structural key operation. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

def Specialized : Op → Prop
  | .call _ ts .. => ts = []
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => False
  | _ => True

def Resolved : Instr → Prop
  | .step op .. => Specialized op
  | _ => True

def Action.Resolved (a : Action) := (∀ op ∈ a.pre, Specialized op) ∧ Selection.Resolved a.last

private def Complete (raw : Instr) : Plan → Prop
  | .ordinary => KeyLower.keyOperand? raw = none
  | .invalid => True
  | .immediate result => Resolved result
  | .worker _ _ ops .. => ∀ op ∈ ops, Specialized op

private theorem complete (i raw pc ins) : Complete ins (plan i raw pc ins) := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> try rfl
  all_goals simp only [plan]
  all_goals repeat' split
  all_goals simp [Complete,Resolved,Specialized]

private theorem resolved (keyless : KeyLower.keyOperand? ins = none)
    (done : instruction src linked names d subst pc ins = some result) : Resolved result := by
  unfold instruction at done
  split at done
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    rfl
  · dsimp only at done
    split at done <;> cases done <;> trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    trivial
  · cases done
    cases ins with
    | step op y z =>
      cases op <;> try trivial <;> try contradiction
      rename_i absent _ _ _
      exact (absent _ _ _ _ _ _ rfl).elim
    | _ => trivial

theorem action_resolved (done : action k src linked names i raw pc ins = some a) : a.Resolved := by
  have ready := complete i raw pc ins
  unfold action at done
  cases p : plan i raw pc ins <;> rw [p] at ready done
  · obtain ⟨out, source, rfl⟩ := Option.map_eq_some.mp done
    exact ⟨by simp, resolved ready source⟩
  · contradiction
  · cases done; exact ⟨by simp, ready⟩
  · obtain ⟨_, _, rfl⟩ := Recipe.invoked done
    exact ⟨ready, rfl⟩

private theorem materialized (done : materialize raw.code pc (Context.expansion c i raw pc ins) = .ok a) : a.Resolved := by
  cases eq : Context.expansion c i raw pc ins <;> simp only [eq, materialize] at done
  · repeat' split at done
    all_goals first | contradiction | cases done; exact ⟨by simp, True.intro⟩
  · cases done
    exact action_resolved eq

private theorem indexed {xs : Array α} {ys : Array β} {f : Nat → α → Result β} {P : β → Prop}
    (done : xs.mapIdxM f = .ok ys) (keeps : ∀ i x y, f i x = .ok y → P y) : ∀ y ∈ ys.toList, P y := by
  have list : xs.toList.mapIdxM f = .ok ys.toList := by rw [← Array.toList_mapIdxM, done]; rfl
  suffices ∀ (xs : List α) (acc : Array β), (∀ y ∈ acc.toList, P y) →
      List.mapIdxM.go f xs acc = .ok ys.toList → ∀ y ∈ ys.toList, P y from this _ #[] (by simp) list
  intro items
  induction items with
  | nil => intro acc valid same; rw [← Except.ok.inj same]; exact valid
  | cons head tail ih =>
    intro acc valid done
    obtain ⟨v, first, rest⟩ := Result.bind_ok done
    apply ih (acc.push v) _ rest
    simp only [Array.push_toList, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨valid,keeps _ _ _ first⟩

def Instructions (code : Array Instr) := ∀ i ∈ code.toList, Resolved i

private theorem Instructions.push (h : Instructions xs) (ok : Resolved i) : Instructions (xs.push i) := by
  simp only [Instructions, Array.push_toList, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨h,ok⟩

private theorem scan {f : α → σ → Id (ForInStep σ)} (P : σ → Prop)
    (done : forIn (m := Id) xs init f = result) (start : P init)
    (keeps : ∀ x ∈ (xs : List α), ∀ s, P s → ∃ t, f x s = .yield t ∧ P t) : P result := by
  induction xs generalizing init with
  | nil => cases done; exact start
  | cons x xs ih =>
    obtain ⟨t,eq,next⟩ := keeps x List.mem_cons_self _ start
    rw [List.forIn_cons,eq] at done
    exact ih done next (fun y hy => keeps y (List.mem_cons_of_mem _ hy))

private def Placed (xs : Array (Nat × Instr)) := Instructions (xs.map Prod.snd)

private theorem Placed.push (h : Placed xs) (ok : Resolved i) : Placed (xs.push (pc,i)) := by
  unfold Placed at *
  simpa using Instructions.push h ok

private def Both (s : MProd (Array (Nat × Instr)) (Array (Nat × Instr))) := Placed s.1 ∧ Placed s.2

theorem assemble_resolved (all_ : ∀ a ∈ steps.toList, Action.Resolved a) : Instructions (assemble steps) := by
  simp only [assemble, layout, ← Array.forIn_toList, pure_bind]
  generalize run : forIn (m := Id) steps.toList _ _ = batch
  have valid : Both batch := by
    apply scan Both run (by simp [Both, Placed, Instructions])
    intro a member s prev
    have ready := all_ a member
    obtain ⟨pre,last⟩ := a
    cases pre with
    | nil => exact ⟨_,rfl,prev.1.push ready.2,prev.2⟩
    | cons op later =>
      have first := List.forall_mem_cons.mp ready.1
      refine ⟨_,rfl,prev.1.push first.1,Placed.push ?_ ready.2⟩
      apply scan Placed rfl prev.2
      exact fun x mem b prior => ⟨_,rfl,prior.push (first.2 x mem)⟩
  obtain ⟨entries,extras⟩ := batch
  change Instructions ((entries ++ extras).map Prod.snd)
  simp only [Array.map_append, Instructions, Array.toList_append, List.forall_mem_append]
  exact valid

theorem Original.instructions (original : Original c i raw q) : Instructions q.code := by
  obtain ⟨steps, made, _, code⟩ := original.assembled
  rw [code]
  exact assemble_resolved (indexed made (fun _ _ _ run => materialized run))

theorem Validation.instructions (cert : Validation src linked graph names root)
    (helpers : ∀ q ∈ cert.keys.library.procs, Instructions q.code) (member : a ∈ cert.meaning.procs) :
    Instructions a.code := by
  rcases cert.origins _ member with ⟨_,_,original⟩ | ⟨_,library⟩
  · exact original.instructions
  · rw [Checked.findProc?_eq] at library
    exact helpers _ (List.mem_of_find?_eq_some library)

theorem Validation.empty_library (cert : Validation src linked graph names root) (empty : cert.keys.requests = []) :
    cert.keys.library.procs = [] := by
  have built := cert.generated
  simp only [empty,recipes,List.isEmpty_nil,↓reduceIte] at built
  rw [← Except.ok.inj built]

end Vive.Compiler.Correspondence.Selection
