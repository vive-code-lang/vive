-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Provider

/-! The actual shared_new wrapper either returns the original
    queue or moves it into a fresh cell with one share. Both the
    allocation and provider-refusal paths retain the token. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Lane (ReturnsAs)
open SharedCell.Creation (args handles charged offered)
open Dialogue (visible)
variable {x : Input} {oracle : Oracle σ} {load : σ → Store} {l : Linked source p q}

def Created (x : Input) (ty : Ty) (base : Store) (clones : Nat) (flag : Bool)
    (stop : Machine.Stop) (mem : Memory) (k : σ) (load : σ → Store) :=
  (ReturnsAs stop false (args x.buffer) ∧ mem = charged x.memory false ∧ load k = base) ∨
    ∃ id_, ReturnsAs stop true (handles id_) ∧ mem = x.provided ∧ offered x.policy x.memory ∧
      Fresh base id_ ∧ (x.scope base clones ty id_).lent.ready load x.buffer flag k

theorem Supply.opened (given : Supply l x oracle load) (initial : live x (load h) clones flag)
    (run : l.bindings.create.invoke p x.policy oracle (args x.buffer) x.memory h stop mem k) :
    Created x l.element (load h) clones flag stop mem k load := by
  rw [l.create.execution l.opens] at run
  obtain ⟨xs,j⟩ := (SharedCell.Creation.Certificate.returns given.create.staged).mp ⟨_,run,rfl⟩
  generalize eq : visible l.create.proc.decl.args.length stop = seen at j
  have care {ok slots} (h : seen = .returned ok slots) : mem = charged x.memory ok := by
    rw [h] at j
    exact j.account given.create
  rw [l.size] at eq
  cases j with
  | denied _ => exact .inl ⟨SharedCell.reveal eq,care rfl,rfl⟩
  | refused _ call bank =>
    obtain ⟨shares,tokens⟩ := given.refused _ _ _ _ call
    exact .inl ⟨SharedCell.reveal eq,care rfl,Store.ext bank shares tokens⟩
  | issued ok call fresh bank =>
    obtain ⟨free,shares,tokens⟩ := given.accepted _ _ _ _ _ call
    have signal_ := congrArg Store.tokens initial.kept
    exact .inr ⟨_,SharedCell.reveal eq,care rfl,ok,⟨fresh,free⟩,Store.ext bank shares (tokens.trans signal_.symm)⟩

end Vive.Core.Reference.Library.TaskGroup.Group
