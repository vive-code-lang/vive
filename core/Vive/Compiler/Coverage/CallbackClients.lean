-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Callbacks.Borrowed
import Vive.Compiler.Rendered.Callbacks.Lines
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Declarations.Linked

/-! Check the enclosing client and callback workers in the selected C unit. The ordinary query uses the emitted worker bodies and describes the required external service. A consumer supplying the host C definition can discharge that premise with the corresponding public certificate. -/
namespace Vive.Compiler.Coverage

open Core ProofReport Rendered.Callbacks
open JsonOutput (Value)
open Reference.Library

private def assumptions :=
  ["The host uses the selected synchronous, nonescaping callback ABI and valid stable input objects",
   "C compilation, linkage and execution implement the parsed definitions with uint64_t words and 64-bit size_t"]

private def typed {k : BorrowedCallback.Kind} (plan : Borrowed.Plan k p q) (m : Native.Module) (u : C.TranslationUnit) : Result Value := do
  discard (Borrowed.validate plan m u (m.symbol q.decl.name))
  let base := "Vive.C.Callback.Borrowed."
  let fact := match k with
    | .read => "The parsed worker reads the shared receiver's word for each invocation and preserves the borrowed item"
    | .weigh => "The parsed worker refuses an empty typed slice before reading its elements. Otherwise it returns the bias plus the key times the first word at the supplied array offset, modulo 2^64"
  return conditional (["Handler.exec","Handler.invoke","Client.run","Client.forwarded"].map (base ++ ·) ++
    ["Vive.Core.Reference.Library.BorrowedCallback.Plan.replay"])
    [fact,"The enclosing worker and source client agree on the host's final result and the ordered replies of every finite adaptive callback dialogue"]
    (assumptions ++ ["The source and native provider see the same sequence of host choices. Each requested slice length fits size_t"])

private def scanned (k : Lines.Kind) (plan : Lines.Plan k p q) (m : Native.Module) (u : C.TranslationUnit) : Result Value := do
  let port ← Lines.prepare k plan m u
  unless Lines.Valid k plan port (m.symbol q.decl.name) do throw "different C callback or caller path"
  let (ns,handler,behavior,post) := match k with
    | .score => ("Score","Weigh","The parsed handler checks the limit, edits the captured counter and returns the length times its new value. An oversized line stops the scan on refusal",
        "The caller returns the weighted sum plus the final row counter on success")
    | .cancel => ("Cancel","Stop","The first submitted part faults. The parsed trampoline, provider adapter and client propagate that fault past the source fallback",
        "The empty scan invokes no callback and returns zero. An ordinary provider refusal reaches the fallback")
  let base := "Vive.C.Callback.Lines."
  return conditional [base ++ handler ++ ".exec",base ++ handler ++ ".scan",base ++ ns ++ ".Client.reply",
      base ++ ns ++ ".Client.run","Vive.Core.Reference.Library.VisitLines." ++ ns ++ ".Plan.replay"]
    [behavior,post,"The source and C handlers produce the same invocation history and return at the same part"]
    (assumptions ++ ["For the scan result the supplied C implementation must be accepted by Vive.C.Callback.Lines.capture. It processes LF-delimited byte ranges and stops on the first failed callback"])

def callbackClient (p : Checked) (m : Native.Module) (u : C.TranslationUnit) (name : String) : Result Value := do
  let some q := p.findProc? name | throw "missing callback client"
  let src := p.declarations
  let calls := Dialogue.callees p q
  for k in [BorrowedCallback.Kind.weigh,.read] do
    if let some b := BorrowedCallback.select? k src p q calls then return ← typed b m u
  for k in [Lines.Kind.score,.cancel] do
    if let some b := Lines.source k p q calls then return ← scanned k b m u
  throw "no client contract for the selected provider and callback"

end Vive.Compiler.Coverage
