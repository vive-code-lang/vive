-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected.Synchronized

/-! Check the engine selected independently on each side of the
optimizer, sharing the serial witness already validated for this graph. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference Correspondence
open Banks (scheduled)

abbrev Ordinary (p q : Checked) (name : String) := Except Failure ((mode : Assumptions) × Optimization.Certificate p q name mode)

def inspect (p q : Checked) (root : String) (old : Ordinary p q root) (choices : List Worker := []) :
    Result (Certificate p q root) :=
  match left : p.findProc? root,right : q.findProc? root with
  | some a,some b => do
    if plain : scheduled p = false ∧ scheduled q = false then
      let ⟨_,cert⟩ ← old.mapError (·.reason)
      return ⟨a,b,left,right,.serial,fromSerial cert left right plain.1 plain.2⟩
    let stage := Scheduling.certify p q root
    if sync : scheduled p ∧ scheduled q then
      if let .ok pair := stage then
        return ⟨a,b,left,right,.clock,fromClock pair left right sync.1 sync.2⟩
    if let some c := Banks.select p q root choices then
      return ⟨c.before,c.after,c.source,c.target,.banks,fromBanks c⟩
    if let some c := Scheduled.select p q root then
      return ⟨c.worker.before,c.worker.after,c.worker.source,c.worker.target,.projected,fromProjection c⟩
    match stage with
    | .error why => throw why
    | .ok _ => throw "the prepared graph selects a different interpreter"
  | _,_ => .error "missing selected or prepared worker"

end Vive.Compiler.Optimization.Selected
