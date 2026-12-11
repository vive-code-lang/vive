-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Elaborate
import Vive.Model.Certificate
import Vive.Runtime.Grants

/-! Check a projected procedure graph and the host's entry contract. -/

namespace Vive.Model.Scheduler

open Vive.Runtime.Service (Grants)
open Language
open Standard (Ctx Op Cut)

abbrev Instruction := Language.Instr Op Cut
abbrev Procedure := Elaborate.SourceProc Ctx Op Cut
abbrev Source := Elaborate.Source Ctx Op Cut
abbrev Checked := Model.Certificate Standard.rules

/-- Certify a resolved scheduler graph with the model's block invariants. -/
def infer (symbols : Array FrameCalls.Proc) (cold : Array Bool) (source : Source) : Except Elaborate.Error Checked := do
  match accepted : Elaborate.infer Standard.rules source with
  | .ok core => return ⟨symbols, cold, core, Elaborate.infer_checked _ _ accepted⟩
  | .error err => throw err

def certify (symbols : Array FrameCalls.Proc) (cold : Array Bool) (source : Source) : Frontend.Result Checked :=
  (infer symbols cold source).mapError fun err =>
    let name := (symbols[err.proc]?.map (·.name)).getD s!"procedure {err.proc}"
    let block := err.block.elim "" fun pc => s!" block {pc}"
    s!"{name}{block}: {err.reason}"

/-- Submit a resolved procedure table with raw slots and optional cold hints. -/
def certifyNamed (procs : List (String × Procedure))
    (isCold : String → Bool := fun _ => false) : Frontend.Result Checked := do
  if procs.isEmpty then throw "no procedures"
  let names := procs.map Prod.fst
  unless names.Nodup do throw "duplicate procedure name"
  let symbols := names.toArray.map fun name => ({name, origin := "", slots := []} : FrameCalls.Proc)
  certify symbols (names.map isCold).toArray (procs.map Prod.snd)

structure Executable (p : Checked) where
  mainId : Nat
  decl : Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  hostEntry : p.checkHostEntry mainId 0 = .ok ()
  grants : Grants
  fresh : decl.entry = grants.entry
  terminal : ∀ b, grants.terminal (pick decl.exits b)

def checkExecutable (p : Checked) : Frontend.Result (Executable p) := do
  let i ← Frontend.nameIndex "entry procedure" "main" p.names
  match host : p.checkHostEntry i 0, found : p.core[i]? with
  | .error message, _ => throw message
  | .ok (), none => throw "missing entry procedure"
  | .ok (), some decl =>
    let grants := Grants.ofEntry decl.entry
    if start : decl.entry = grants.entry then
      if ends : grants.terminal decl.exits.1 ∧ grants.terminal decl.exits.2 then
        return ⟨i, decl, found, host, grants, start, fun b => by cases b <;> first | exact ends.2 | exact ends.1⟩
      else throw "both main exits must release owners, close FIFO ends, observe a granted publication and settle a granted transaction"
    else throw "main must start with vacant slots and only fresh grants (@tx, @rx, @pub:root, @txn:fresh)"

end Vive.Model.Scheduler
