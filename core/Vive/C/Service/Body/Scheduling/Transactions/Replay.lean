-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.History

/-!
# Replaying a marked prefix on the parsed transaction header

Run exactly the transaction calls occurring in the observed prefix,
in their service order. The raw globals and the formatted report
reproduce the final application count and the collected receipts.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

def replay (k : Runtime.Transaction.Kernel) (cfg : RunOptions) (s : Snapshot) (ops : List Command) :=
  ops.foldl (fun v cmd => (k.invoke cfg v cmd).2) s

theorem Mark.skip {e : Mark} (h : e.op = none) : e.after cfg = e.before := by simp [after,delivered,receipt,h,Option.orElse]

theorem Ledger.replayed (ok : Ledger ws cfg s es t) :
    replay (.standard mode) cfg s (es.filterMap Mark.op) = t := by
  induction ok with
  | done => rfl
  | @next e _ _ _ _ _ _ ih =>
    rw [List.filterMap_cons]
    cases hit : e.op with
    | none => simpa [Mark.skip hit] using ih
    | some cmd =>
      unfold replay
      simp only [List.foldl_cons,Mark.raw hit]
      exact ih

def readback (header : String) (mode : Bool) (cfg : RunOptions) (es : List Mark) :=
  (Runtime.Transaction.Parser.read header mode).map fun k => replay k cfg {} (es.filterMap Mark.op)

theorem Ledger.globals (ok : Ledger ws cfg {} es t) (cert : Runtime.Transaction.Certificate header mode) :
    readback header mode cfg es = some t := by simp [readback,cert.read,ok.replayed]

def printed (header : String) (cfg : RunOptions) (es : List Mark) :=
  (Runtime.Transaction.Parser.read header true).bind fun k => k.report (replay k cfg {} (es.filterMap Mark.op))

theorem Ledger.report (ok : Ledger ws cfg {} es t) (cert : Runtime.Transaction.Certificate header true) :
    printed header cfg es = some ⟨applied es cfg,(es.filterMap Mark.receipt).map (17,·)⟩ := by
  have counted : t.applied.toNat = applied es cfg := by simpa using ok.counted
  have actions : t.receipt.toList = es.filterMap Mark.receipt := by simpa using ok.receipts
  simp only [printed,cert.read,Option.bind,ok.replayed,Runtime.Transaction.Kernel.report,counted,actions]
  rfl

end Vive.C.Service.Body.Scheduling.Transactions
