-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization
import Vive.Core.Result.Lists

/-! The meaning assembled from an admitted instance resolves every call
    to a concrete worker and expands every structural key operation. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

def Specialized : Op → Prop
  | .call _ ts .. => ts = []
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. | .openScalar .. => False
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
  · obtain ⟨_,_,target⟩ := Option.bind_eq_some.mp done
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp target
    rfl
  · dsimp only at done
    split at done <;> cases done <;> trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp done
    trivial
  · cases done
    cases ins with
    | step op y z =>
      cases op <;> try trivial <;> try contradiction
      case call =>
        rename_i absent _ _ _ _
        exact (absent _ _ _ _ _ _ rfl).elim
      rename_i absent _ _
      exact (absent _ _ _ _ _ rfl).elim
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

def Instructions (code : Array Instr) := ∀ i ∈ code.toList, Resolved i

theorem assemble_resolved (all_ : ∀ a ∈ steps.toList, Action.Resolved a) : Instructions (assemble steps) := by
  intro ins member
  rw [assemble,Array.toList_map] at member
  obtain ⟨row,inside,rfl⟩ := List.mem_map.mp member
  obtain ⟨act,hit,source⟩ := layout_source inside
  have resolved := all_ act (Array.mem_toList.mpr (Array.mem_of_getElem? hit))
  rcases source with last | ⟨op,pre,_,step⟩
  · rw [last]; exact resolved.2
  · rw [step]; exact resolved.1 op pre

theorem Original.instructions (original : Original c i raw q) : Instructions q.code := by
  obtain ⟨steps, made, _, code⟩ := original.assembled
  rw [code]
  apply assemble_resolved
  intro act inside
  obtain ⟨pc,hit⟩ := List.mem_iff_getElem?.mp inside
  rw [expand_exact made,Array.getElem?_toList,Array.getElem?_mapIdx] at hit
  obtain ⟨ins,_,rfl⟩ := Option.map_eq_some.mp hit
  cases h : c.expansion i raw pc ins with
  | some a => exact action_resolved h
  | none => exact ⟨by simp [omittedAction],True.intro⟩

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
