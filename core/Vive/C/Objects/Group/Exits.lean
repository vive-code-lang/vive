-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks
import Vive.C.Views.Worker.Route

namespace Vive.C.Objects.Group
open Machine (Code)
open Scalar (Tokens)
abbrev Invocation := Views.Call.Site
abbrev Invocation.exit (s : Invocation) := s.toInvocation.exit

def actions (c : Code) (ts : Tokens) := Machine.Cleanup.actions c.registry c.worker.vars ts.length ts

private def quiet (c : Code) (ts : Tokens) (nonempty : Bool) : Option Tokens := do
  let row := actions c ts
  guard (!nonempty || !row.1.isEmpty)
  let _ ← Machine.Cleanup.check c.helpers row.1
  return row.2

def Released (c : Code) (ts : Tokens) :=
  ∀ m, (actions c ts).1.foldlM (Machine.Cleanup.execute c.helpers c.helpers.length) m = some m

private theorem quiet_path (ok : quiet c ts req = some tail) : (actions c ts).2 = tail ∧ Released c ts := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ok
  obtain ⟨proof,_,done⟩ := Option.bind_eq_some.mp rest
  exact ⟨Option.some.inj done,Machine.Cleanup.unchanged proof.down⟩

def minus : Tokens := [.name "return",.symbol "-",.number 1,.symbol ";"]
def negative (c : Code) (ts : Tokens) := c.signed && quiet c ts false == some minus
def aborts (c : Code) (label : String) := c.signed && (c.worker.fetch label).any (negative c)

def dispose (c : Code) (ts : Tokens) : Option String := do
  let (next,[]) ← Scalar.Parser.jump (← quiet c ts true) | none
  return next

theorem disposed {label : String} (ok : dispose c ts = some label) : Scalar.Parser.jump (actions c ts).2 = some (label,[]) ∧ Released c ts := by
  obtain ⟨tail,read,rest⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,jump,end_⟩ := Option.bind_eq_some.mp rest
  split at end_ <;> try contradiction
  cases Option.some.inj end_
  obtain ⟨rfl,val⟩ := quiet_path read
  exact ⟨jump,val⟩

/-- The signed call first routes a negative status to a cleanup
    path ending at return -1. Nonnegative results have the same
    value/result convention as the ordinary boolean call. -/
def signedCall (c : Code) (ts : Tokens) : Option (Invocation × String) := do
  let .symbol "{" :: .name "int" :: .name status :: .symbol "=" :: ts := ts | none
  let (name,args,.symbol ";" :: .name "if" :: .symbol "(" :: .name cmp :: .symbol "<" :: .number 0 ::
      .symbol ")" :: ts) ← Scalar.Parser.callHeadWith Views.Call.Parser.operand ts | none
  let (bad,.name "if" :: .symbol "(" :: .name flag :: .symbol ")" :: ts) ← Scalar.Parser.jump ts | none
  let (yes,ts) ← Scalar.Parser.jump ts
  let (no,[.symbol "}"]) ← Scalar.Parser.jump ts | none
  guard (Scalar.Lexer.identifier status && status != name && !c.worker.vars.any (·.name == status))
  guard (status == cmp && status == flag)
  return (⟨⟨name,args,yes,no⟩,none⟩,bad)

def guarded (c : Code) (ts : Tokens) : Option Invocation := do
  let (site,bad) ← signedCall c ts
  guard (aborts c bad)
  return site

theorem negative_path (ok : negative c ts) : c.signed ∧ (actions c ts).2 = minus ∧ Released c ts := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨h,quiet_path (eq_of_beq k)⟩

theorem abort_path (ok : aborts c bad) :
    ∃ exit_, c.worker.fetch bad = some exit_ ∧ c.signed ∧ (actions c exit_).2 = minus ∧ Released c exit_ := by
  have hit := (Bool.and_eq_true_iff.mp ok).2
  cases h : c.worker.fetch bad with
  | none => simp [h] at hit
  | some t => exact ⟨t,rfl,negative_path (by simpa [h] using hit)⟩

theorem handler (ok : guarded c ts = some inv) :
    ∃ bad exit_, signedCall c ts = some (inv,bad) ∧ c.worker.fetch bad = some exit_ ∧
      c.signed ∧ (actions c exit_).2 = minus ∧ Released c exit_ := by
  obtain ⟨⟨site,bad⟩,call,tail⟩ := Option.bind_eq_some.mp ok
  have h : aborts c bad ∧ site = inv := by simpa [guard,Option.bind_eq_some] using tail
  obtain ⟨exit_,proof⟩ := abort_path h.1
  exact ⟨bad,exit_,h.2 ▸ call,proof⟩

end Vive.C.Objects.Group
