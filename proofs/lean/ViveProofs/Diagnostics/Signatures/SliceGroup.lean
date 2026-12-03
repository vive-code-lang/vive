-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import ViveProofs.Diagnostics.Signatures.SliceLines
import ViveProofs.Diagnostics.Signatures.Values

/-! Lowering an exclusive child signature preserves its worker and emits ordinary wrappers. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

def Wrappers (d : Proc) (ws : List Proc) := ∀ w ∈ ws, Attached d w

@[simp] private theorem empty : Wrappers d [] := by simp [Wrappers]

@[simp] private theorem cons : Wrappers d (a :: rest) ↔ Attached d a ∧ Wrappers d rest := by
  simp [Wrappers]

private theorem pair (x : Attached d a) (y : Attached d b) : Wrappers d [a,b] :=
  cons.mpr ⟨x,cons.mpr ⟨y,empty⟩⟩

private def Good (d : Proc) (g : Group) := Retains d g.worker ∧ Wrappers d g.wrappers

private theorem finish (same : Retains d worker)
    (guard : Bool) (ranges : List Proc) (a b : Proc) (aWide : Attached d a) (bWide : Attached d b) (extra : Wrappers d ranges) :
    Good d {worker,wrappers := a :: b :: (if guard then ranges else [])} := by
  cases guard <;> simp [Good,same,aWide,bWide,extra]

private theorem short (same : Retains d worker)
    (guard : Bool) (ranges : List Proc) (a : Proc) (aWide : Attached d a) (extra : Wrappers d ranges) :
    Good d {worker,wrappers := a :: (if guard then ranges else [])} := by
  cases guard <;> simp [Good,same,aWide,extra]

private theorem plain (hdr : Clone.Header d worker) (prior : SourceRows.All (SourceRows.Source d) worker.body) :
    Good d ⟨worker,[]⟩ := ⟨.carried hdr prior,empty⟩

private theorem children_ {f : List Child → Result Group} {cs : List Slot} {n : Names}
    (ok : (match cs with
      | [child] => pure [Child.mk child.name n.first n.count t] >>= f
      | [left,right] => do
        unless element? right.ty == some t do throw badType
        pure [Child.mk left.name n.first n.count t,Child.mk right.name n.cut n.right t] >>= f
      | _ => throw badCount >>= f) = .ok out) : ∃ spans, f spans = .ok out := by
  split at ok <;> try contradiction
  case' h_2 => split at ok <;> try contradiction
  all_goals
    simp only [pure_bind] at ok
    exact ⟨_,ok⟩

private theorem argument {f : Proc → Result Group} {test : Bool}
    (ok : (if test then ValueInputs.addGenerated worker names >>= f else pure worker >>= f) = .ok out)
    (before : Retains d worker) : ∃ updated, Retains d updated ∧ f updated = .ok out := by
  split at ok
  · obtain ⟨updated,extra,done⟩ := Result.bind_ok ok
    exact ⟨updated,before.trans (newInputs extra),done⟩
  · exact ⟨worker,before,ok⟩

private theorem bounded (ok : lowerProc records scope ids targets n pairs bound d = .ok group) : Good d group := by
  unfold lowerProc at ok
  rcases selected ok with ok | ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  rcases selected ok with ok | ok
  · obtain ⟨_,read,done⟩ := Result.bind_ok ok
    cases Except.ok.inj done
    exact plain ⟨rfl,rfl,rfl⟩ (rewritten read)
  rcases selected ok with ok | ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨spans,ok⟩ := children_ ok
  obtain ⟨linked,_,ok⟩ := Result.bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨rows,read,ok⟩ := Result.bind_ok ok
  have source := rewritten read
  obtain ⟨worker,prior,ok⟩ := argument (d := d) ok (.carried ⟨rfl,rfl,rfl⟩ source)
  obtain ⟨windows,_,ok⟩ := Result.bind_ok ok
  have kept : Retains d {worker with childWindows := windows} := ⟨prior.header,prior.positions⟩
  rcases selected ok with simple | ok
  · cases Except.ok.inj simple; exact ⟨kept,empty⟩
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  rcases selected ok with shorter | full
  · cases Except.ok.inj shorter
    exact short kept _ _ _ (.fixed rfl rfl rfl) (pair (.fixed rfl rfl rfl) (.fixed rfl rfl rfl))
  · cases Except.ok.inj full
    exact finish kept _ _ _ _ (.fixed rfl rfl rfl) (.fixed rfl rfl rfl) (pair (.fixed rfl rfl rfl) (.fixed rfl rfl rfl))

theorem generated (ok : lowerProc records scope ids targets n pairs bound d = .ok g) :
    Retains d g.worker ∧ Wrappers d g.wrappers := bounded ok

theorem group (ok : lowerProc records scope ids targets n pairs bound d = .ok g) :
    Retains d g.worker ∧ g.wrappers.all wide :=
  ⟨(generated ok).1,List.all_eq_true.mpr (fun w m => ((generated ok).2 w m).wide)⟩

end ViveProofs.Diagnostics.Signatures
