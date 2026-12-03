-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Clones
import Vive.Core.Reference.Library.SharedCell.Logged

/-! Extract the three sites of recover_jobs from the checked code.
    The worker first releases the original share, then retries
    close on its root until it receives the queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open SharedCell.Edit (Endpoint endpoint?)
open Machine (findProc)
open Provider (Oracle)
open Dialogue (Target)

def args (s : Scope) : Slots := #[share s,share s,none]
def waiting (s : Scope) : Slots := #[share s,none,none]
def result (jobs : Value) : Slots := #[none,none,some jobs]
def restored (s : Scope) (jobs : Value) (ok : Bool) :=
  if ok then #[none,some jobs] else raw (share s)

structure Linked (p : Checked) (q : CheckedProc) where
  releaseName : String
  closeName : String
  retry : Nat
  done_ : Nat
  entry : VacantLocals q 0
  release : Endpoint p (.procedure releaseName) .release
  close : Endpoint p (.procedure closeName) .close
  drop : q.code[0]? = some (.step (.call releaseName [] [1] []) retry retry)
  again : q.code[retry]? = some (.step (.call closeName [] [0,2] []) done_ retry)
  last : q.code[done_]? = some (.ret true)

def link? (p : Checked) (q : CheckedProc) : Option (Linked p q) := do
  if entry : VacantLocals q 0 then
    match drop : (q.code[0]? : Option Instr) with
    | some (.step (.call r [] [1] []) retry no) =>
      if same : no = retry then
        match again : q.code[retry]? with
        | some (.step (.call c [] [0,2] []) final back) =>
          if eq : back = retry then
            match last : q.code[final]? with
            | some (.ret true) =>
              let release ← endpoint? p (.procedure r) .release
              let close ← endpoint? p (.procedure c) .close
              return ⟨r,c,retry,final,entry,release,close,by simpa [same] using drop,by simpa [eq] using again,last⟩
            | _ => none
          else none
        | _ => none
      else none
    | _ => none
  else none

theorem resolves (f : Endpoint p (.procedure name) op) : findProc p name = .ok f.proc := by
  have eq : f.name = name := by simpa [Dialogue.target,f.ordinary] using f.target
  simpa [eq] using f.found

abbrev Linked.element (l : Linked p q) := l.close.binding.element

end Vive.Core.Reference.Library.TaskGroup.Recovery
