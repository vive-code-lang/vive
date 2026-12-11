-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Tagged
import Vive.Core.Check.Flow.Access
import Vive.Core.Check.Flow.PlainGroups

/-! Frame writes performed by constructors and inspections. The slots
    consumed by a constructor are vacant and its destination carries
    the exact declared origin of the newly assembled value. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env Roots HasOperands From issued fillGroup writeState)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

def Output (g : Env) (s : Live) (op : Op) (out : Live × Live) :=
  out = (Typing.result g s op true,s) ∧ AccessFacts.Sources g s op

private theorem constructor (regular : Typing.edits op)
    (e : Typing.changes op (writeState g op) (Typing.takeState g s op) =
      Typing.group ids (fun _ => .vacant) ++ [(dst,(g.roots dst).elim .live .loan)]) :
    Typing.result g s op true = (moveFields s dst ids).setIfInBounds dst ((g.roots dst).elim .live .loan) := by
  rw [Typing.result_edits regular,e,Typing.apply_tail,Typing.group_apply]
  unfold moveFields
  rw [fill_mark]
  change _ = (fillGroup (s.setIfInBounds dst .vacant) ids (fun _ => .vacant)).setIfInBounds dst _
  rw [Typing.group_comm (w := fun _ => .vacant) (v := .vacant) (.inr rfl),Array.setIfInBounds_setIfInBounds]

theorem pack_result (g : Env) (s : Live) (dst : Nat) (ids : List Nat) :
    Typing.result g s (.pack dst ids) true = (moveFields s dst ids).setIfInBounds dst ((g.roots dst).elim .live .loan) :=
  constructor (by rfl) (by rw [Typing.changes_pack]; rfl)

theorem inject_result (g : Env) (s : Live) (dst tag : Nat) (ids : List Nat) :
    Typing.result g s (.inject dst tag ids) true = (moveFields s dst ids).setIfInBounds dst ((g.roots dst).elim .live .loan) :=
  constructor (by rfl) (by rw [Typing.changes_inject]; rfl)

local macro "collected" h:term : tactic => `(tactic|
  (have go := $h
   repeat' first
     | exact (Except.ok.inj go).symm
     | obtain ⟨_,_,go⟩ := bind_ok go
     | split at go
     | contradiction))

private theorem supplied (x : α) (k : α → Result β) : (Except.ok x >>= k) = k x := rfl

theorem Matched.pack_out (h : Matched c g) (schema : Schema g) (types : HasOperands g (.pack dst ids))
    (ran : transfer c pc blocked s (.pack dst ids) = .ok out) : Output g s (.pack dst ids) out := by
  refine ⟨?_,by simp [AccessFacts.Sources,Typing.writeRoots,Typing.loanSource]⟩
  rw [pack_result]
  cases named : (c.slot dst).origins
  · rw [h.none_ _ named]
    simp only [transfer,named,bind_assoc,pure_bind] at ran
    obtain ⟨_,action,done⟩ := bind_ok ran
    cases Except.ok.inj done
    apply congrArg (·,s)
    collected action
  obtain ⟨roots,hit,_⟩ := source_pack named ran
  have own := h.named dst _ _ named hit
  change c.names.resolve _ = .ok roots at hit
  rw [own]
  rcases schema.root_shape (Bounded.pack types).1 (Typing.fields_own types.1.2) own with ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  all_goals
    simp only [transfer,named,hit,supplied,bind_assoc,pure_bind] at ran
    obtain ⟨_,action,done⟩ := bind_ok ran
    cases Except.ok.inj done
    apply congrArg (·,s)
    collected action

theorem Matched.inject_out (h : Matched c g) (schema : Schema g) (types : HasOperands g (.inject dst tag ids))
    (ran : transfer c pc blocked s (.inject dst tag ids) = .ok out) : Output g s (.inject dst tag ids) out := by
  refine ⟨?_,by simp [AccessFacts.Sources,Typing.writeRoots,Typing.loanSource]⟩
  rw [inject_result]
  cases named : (c.slot dst).exactRoot?
  · have bare : g.roots dst = none := by
      cases eq : g.roots dst <;> try rfl
      have tagged := schema.tagged (Bounded.inject types) types.1.2 (by rw [eq]; rfl)
      obtain ⟨_,owner⟩ := Option.isSome_iff_exists.mp tagged.owner
      obtain ⟨key,found⟩ := h.single schema (Bounded.inject types).1 owner
      rw [named] at found
      contradiction
    rw [bare]
    simp only [transfer,named,bind_assoc,pure_bind] at ran
    collected ran
  obtain ⟨j,hit,_,_,_,out_⟩ := source_inject named ran
  rw [h.exact (by rwa [←h.slots]) hit]
  refine Prod.ext out_ ?_
  dsimp only [transfer] at ran
  obtain ⟨_,_,done⟩ := bind_ok ran
  cases Except.ok.inj done
  rfl

end Vive.Core.Check.Flow.Product
