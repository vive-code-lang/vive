-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

private theorem alternatives (yes : Controls (ofBlock a) (Elaboration.statements a))
    (no : Controls (ofBlock b) (Elaboration.statements b)) :
    Controls (either (ofBlock a) (ofBlock b)) (Elaboration.branches site #[a,b].attach fun item => Elaboration.statements item.val) := by
  let xs := #[a,b]
  have tests : ∀ (x : {i // i ∈ xs}), Controls (ofBlock x.val) (Elaboration.statements x.val) := by
    rintro ⟨body,mem⟩
    simp [xs] at mem
    rcases mem with rfl | rfl <;> assumption
  have result := choices (site := site) (arms := xs.attach) (paths := fun x => ofBlock x.val)
    (action := fun x => Elaboration.statements x.val) (fun x _ => tests x)
  change Controls (choice [ofBlock a,ofBlock b]) _ at result
  rw [choice_pair] at result
  exact result

theorem conditional (l : Controls (ofBlock a) (Elaboration.statements a))
    (r : Controls (ofBlock b) (Elaboration.statements b)) :
    Controls (command (.branch t a b)) (check (.branch t a b) top) := by
  simp only [command,ofStmt,check,Elaboration.statement,bind_pure]
  apply Controls.before (fresh_still _)
  intro k
  apply Controls.then_ (Relates.discard (expr t _))
  intro _
  exact alternatives l r

abbrev Case := Token × Array Token × Array Stmt

private abbrev body (ty : Ty) (x : Case) : Solve Bool :=
  bindOutcomeFields x.1 x.2.1 ty >>= fun _ => Elaboration.statements x.2.2

variable {arms : Array Case}

private theorem casesBlock (h : ∀ x ∈ arms, Controls (ofBlock x.2.2) (Elaboration.statements x.2.2)) :
    Controls (choice (arms.attach.toList.map (fun x => ofBlock x.val.2.2)))
      (Elaboration.branches site arms.attach fun x => body ty x.val) := by
  refine @choices site {a : Case // a ∈ arms} arms.attach (fun x => ofBlock x.val.2.2) (fun x => body ty x.val) ?_
  intro x _
  exact Controls.before (bindOutcomeFields_still ..) (fun _ => h _ x.property)

theorem matchStmt (h : ∀ x ∈ arms, Controls (ofBlock x.2.2) (Elaboration.statements x.2.2)) :
    Controls (command (.matchValue t e arms)) (check (.matchValue t e arms) top) := by
  simp only [command,ofStmt,check,Elaboration.statement,bind_pure,pure_bind]
  apply Controls.then_ (beforeMatch e)
  intro ty
  with_reducible apply Controls.before
  · preserve
  intro _
  with_reducible apply Controls.after (casesBlock h)
  · preserve
  · yields

end ViveProofs.Scheduling.Scope.Usage
