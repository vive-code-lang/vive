-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! The elaborator stops before the first unreachable statement.
    The entry flag allows host captures only in a leading prefix. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def blocked (st : Stmt) : Solve Unit := do
  atSite (((← get).heads[st.site.key]?).map (·.toSite) |>.getD st.site)
    "S_UNSUPPORTED" "unreachable statements are outside scalar-0"

private def leading (st : Stmt) (lead : Bool) := if st matches .capture .. then lead else false

def scan : List Stmt → Bool → Bool → Solve Bool
  | [],_,done => pure done
  | s::xs,lead,done => do
    if done then blocked s
    let lead := leading s lead
    scan xs lead (← action s lead)

private def advance (s : Stmt) (state : MProd Bool Bool) : Solve (ForInStep (MProd Bool Bool)) := do
  if state.2 then blocked s
  let lead := leading s state.1
  return .yield ⟨lead,← action s lead⟩

private theorem each (xs : List Stmt) (lead done : Bool) :
    (forIn xs (MProd.mk lead done) advance >>= fun z => pure z.2) = scan xs lead done := by
  induction xs generalizing lead done with
  | nil => simp [scan]
  | cons s xs ih =>
    cases done <;> simp only [List.forIn_cons,advance,scan,bind_assoc,pure_bind,ih,Bool.false_eq_true,↓reduceIte]

theorem body (xs : Array Stmt) (top) : statements xs top = scan xs.toList top false := by
  rw [Elaboration.statements.eq_def xs top,←each,Array.forIn_toList]
  unfold advance blocked leading action
  simp only [pure_bind,bind_assoc]
  congr 2
  funext st member prev
  cases st <;> cases prev <;> simp

theorem continue_ : scan (s::xs) lead false = (action s (leading s lead) >>= scan xs (leading s lead)) := by
  simp [scan]

theorem unreachable_ (xs : List Stmt) (q : Problem) : ∃ msg, scan (s::xs) lead true q = .error msg q := by
  simp only [scan,↓reduceIte]
  exact ⟨_,rfl⟩

end ViveProofs.Inference.Bodies.Blocks
