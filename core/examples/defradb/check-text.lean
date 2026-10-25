import Vive.LowLevel

/-! Run after building the unified frontend:
    lake build Vive.LowLevel
    lake env lean examples/defradb/check-text.lean
These are settlement-only textual fixtures. The cursor extension is exercised
separately by check.lean through the generic source IR. -/
namespace Vive.TxnCursor.TextExamples

private def client := include_str "transaction.vive"
private def retry := include_str "transaction-retry.vive"
private def dropped := include_str "transaction-drop-pending.vive"
private def pendingCancel := include_str "transaction-pending-cancel.vive"

private def executable (source : String) : Bool :=
  match StandardFrontend.compile source with
  | .error _ => false
  | .ok program => (LowLevel.checkExecutable program).isOk

-- No channel endpoints or publication capability are needed by this client.
#guard executable client
#guard executable pendingCancel
#guard ! (StandardFrontend.compile (client.replace "import transaction" "")).isOk

#guard ! (StandardFrontend.compile retry).isOk
#guard executable (retry.replace
  "uncertain:\n  transaction.submit -> applied unapplied"
  "uncertain:\n  transaction.reconcile -> applied unapplied")

#guard ! (StandardFrontend.compile dropped).isOk
#guard executable (dropped.replace
  "uncertain:\n  return err"
  "uncertain:\n  transaction.reconcile -> applied unapplied\nunapplied:\n  transaction.abandon\n  transaction.finish-unapplied\n  return err")

end Vive.TxnCursor.TextExamples
