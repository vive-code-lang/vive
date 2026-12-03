-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Statements
import ViveProofs.Effects.Generation.Blocks
import ViveProofs.Effects.Generation.Expressions

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- Nested statement blocks in an ordinary function. A task scope records
    authority at its own declaration, before checking its children. -/
def subblocks : Stmt → Array (Array Stmt)
  | .branch _ yes no => #[yes,no]
  | .matchValue _ _ arms => arms.map (·.2.2)
  | .loop _ body | .count _ _ body | .patternBind _ _ _ body => #[body]
  | _ => #[]

/-- There is a task scope along a lexical path from this statement. -/
inductive ScopeIn : Stmt → Prop where
  | scope : ScopeIn (.taskScope t body)
  | inside (sub : body ∈ subblocks st) (member : child ∈ body) (scope : ScopeIn child) : ScopeIn st

def InBlock (body : Array Stmt) := ∃ st ∈ body, ScopeIn st

theorem scope_iff : ScopeIn st ↔ (∃ t body, st = .taskScope t body) ∨ ∃ body ∈ subblocks st, InBlock body := by
  constructor
  · intro h
    cases h with
    | scope => exact .inl ⟨_,_,rfl⟩
    | inside sub mem child => exact .inr ⟨_,sub,_,mem,child⟩
  · rintro (⟨_,_,rfl⟩ | ⟨_,sub,_,mem,task⟩)
    · exact .scope
    · exact .inside sub mem task

@[effect_steps] theorem annotated_records (t) : Records False (annotated t) := by
  unfold annotated
  apply Records.before Records.get
  intro q
  dsimp only
  apply Records.before Records.get
  intro u
  split
  · exact Records.pure _
  split <;> preserves_scopes

@[effect_steps] theorem expected?_records (t) : Records False (expected? t) := by
  unfold expected?
  preserves_scopes

@[effect_steps] theorem outcome_records (e) : Records False (outcome e) := by
  unfold outcome
  preserves_scopes

private theorem pair_records (site : Site) (yes no : Array Stmt)
    (f : {x // x ∈ #[yes,no]} → Solve Bool) (h : ∀ x, Records (InBlock x.val) (f x)) :
    Records (InBlock yes ∨ InBlock no) (branches site #[yes,no].attach f) := by
  simpa using branches_attach (event := InBlock) site #[yes,no] f h

private theorem match_records (site : Site) (arms : Array (Token × Array Token × Array Stmt))
    (f : {x // x ∈ arms} → Solve Bool) (h : ∀ x, Records (InBlock x.val.2.2) (f x)) :
    Records (∃ body, (∃ tag names, (tag,names,body) ∈ arms) ∧ InBlock body)
      (branches site arms.attach f) := by
  have eq : (∃ arm ∈ arms, InBlock arm.2.2) ↔ ∃ body, (∃ tag names, (tag,names,body) ∈ arms) ∧ InBlock body := by
    constructor
    · rintro ⟨⟨t,n,b⟩,mem,hit⟩
      exact ⟨b,⟨t,n,mem⟩,hit⟩
    · rintro ⟨b,⟨t,n,mem⟩,hit⟩
      exact ⟨(t,n,b),mem,hit⟩
  rw [← eq]
  exact branches_attach (event := fun a => InBlock a.2.2) site arms f h

private theorem marks (i : Nat) : Records True (modify fun q => {q with task := true, taskDepth := i}) := by
  refine Records.modify _ fun q => ?_
  exact ⟨by simp, fun _ h => h, id⟩

private theorem marks_then {next : Unit → Solve α} {p : Prop} (i : Nat) (h : ∀ x, Records p (next x)) :
    Records True (modify (fun q => {q with task := true, taskDepth := i}) >>= next) := by
  simpa using Records.combine (marks i) h

local macro "tracks_scopes" : tactic => `(tactic|
  repeat' first
    | with_reducible apply pair_records
    | with_reducible apply match_records
    | (with_reducible apply marks_then
       case p => rename_i spec; exact InBlock spec.val.tail)
    | with_reducible apply nested_records
    | with_reducible apply Records.reject
    | (with_reducible apply Records.before
       case hm => preserves_scopes; done)
    | with_reducible apply Records.after
    | scope_step)

theorem statement_records (st : Stmt) (prefix_ : Bool)
    (block : (xs : Array Stmt) → sizeOf xs < sizeOf st → Solve Bool)
    (h : ∀ xs lt, Records (InBlock xs) (block xs lt)) :
    Records (ScopeIn st) (statement st prefix_ block) := by
  cases st <;> simp [scope_iff,subblocks]
  case' ret s value => cases value
  all_goals unfold Elaboration.statement
  all_goals first
    | (preserves_scopes; done)
    | tracks_scopes

theorem statements_records (xs : Array Stmt) (top : Bool) :
    Records (InBlock xs) (Elaboration.statements xs top) := by
  induction xs, top using Elaboration.statements.induct with
  | case1 xs top ih =>
    unfold Elaboration.statements InBlock
    apply Records.after
    · apply Records.each'
      · intro st mem b
        have step (cap : Bool) := statement_records st cap (fun body _ => Elaboration.statements body) (ih st mem)
        cases b
        tracks_scopes
      · intro st mem b
        cases b
        simp [Yields, ViveProofs.Parser.reads_ite]
    · intro b
      cases b
      exact Records.pure _

end ViveProofs.Effects.Generation
