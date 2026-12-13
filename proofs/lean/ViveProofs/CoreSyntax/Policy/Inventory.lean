-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Parallel

/-! A restriction is issued at a named call's source location
    with its concrete type arguments and exact policy. The
    body and code are traversed in matching PC order. -/
namespace ViveProofs.CoreSyntax.Policy.Inventory
open Vive.Core (CheckedProc Line Instr Ty)
open Vive.Core.Requirements (Use)
open Vive.Core.Effects (Permit)
open Vive.Core.Parallel (restrictions)

def restricted (loc name : String) (types : List Ty) (perms : List Permit) : Use :=
  ⟨.restricted ⟨name,types⟩ (.allows perms),loc,.direct "restricted call",[]⟩

def isolated (loc name : String) (types : List Ty) : Use :=
  ⟨.isolated ⟨name,types⟩,loc,.direct "isolated call",[]⟩

def initial (q : CheckedProc) : List Use :=
  if q.decl.deadlockFree then
    [⟨.restricted ⟨q.decl.name,q.decl.params.map Ty.var⟩ .deadlockFree,q.decl.location,.direct "deadlock_free",[]⟩]
  else []

def issued (ln : Line) : Instr → List Use
  | .step (.call f ts ..) .. =>
    (if ln.isolatedCall then [isolated ln.location f ts] else []) ++
      (ln.effectLimit.map (restricted ln.location f ts)).toList
  | _ => []

def rows (q : CheckedProc) (i : Nat) : List Line → List Use
  | [] => []
  | l::ls => if i < q.code.size then rows q (i+1) ls ++ issued l q.code[i]! else []

private def indexes (q : CheckedProc) (i : Nat) : Std.Range := {start := i, stop := q.code.size, step_pos := Nat.zero_lt_one}

private theorem next (q : CheckedProc) (i : Nat) :
    Stream.next? (indexes q i) = if i < q.code.size then some (i,indexes q (i+1)) else none := rfl

private abbrev State := MProd Std.Range (List Use)
private abbrev Step := Line → State → Id (ForInStep State)

private def Moves (q : CheckedProc) (visit : Step) :=
  ∀ l i acc, visit l ⟨indexes q i,acc⟩ =
    if i < q.code.size then .yield ⟨indexes q (i+1),issued l q.code[i]! ++ acc⟩ else .done ⟨indexes q i,acc⟩

private theorem walk (moves : Moves q visit) (i : Nat) (acc : List Use) (lines : List Line) :
    (forIn lines (⟨indexes q i,acc⟩ : State) visit).run.2 = rows q i lines ++ acc := by
  induction lines generalizing i acc with
  | nil => rfl
  | cons line ls ih =>
    rw [List.forIn_cons,moves,rows]
    split
    · rw [List.append_assoc]; exact ih ..
    · rfl

theorem restrictions_eq (q : CheckedProc) : restrictions q = rows q 0 q.decl.body.toList ++ initial q := by
  unfold restrictions initial
  cases d : q.decl.deadlockFree
  all_goals
    simp only [d,Bool.false_eq_true,if_false,if_true,pure_bind]
    rw [←Array.forIn_toList]
    apply walk
    intro ln i acc
    dsimp only
    rw [next]
    by_cases inside : i < q.code.size
    · simp only [inside,if_true]
      generalize q.code[i]! = op
      cases perm : ln.effectLimit <;> cases iso : ln.isolatedCall
      all_goals
        simp only [Bool.false_eq_true,if_true,if_false,pure_bind]
        unfold issued
        split <;> simp [perm,iso,isolated,restricted,Use.direct,pure,bind,Id.instMonad]
    · simp [inside,pure,Id.instMonad]

end ViveProofs.CoreSyntax.Policy.Inventory
