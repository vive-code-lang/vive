-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Source
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.ResidentEdit
open JsonOutput (Value encode)

def report {v : Selection.Validation src linked graph named root}
    (c : Whole.Certificate catalog v) : List (String × Value) :=
  let workers := c.members.countP (fun m => (request? m.authored).isSome)
  if workers == 0 then [] else
  match certify c with
  | .error why => [("sourceResidentEdit",ProofReport.unsupported graph root none why)]
  | .ok _ =>
    let theorems := ["Certified.member","Worker.correct","Worker.atCall","Worker.denied","Before.execution","Call.prepare","Call.invokes","Worker.live","Worker.responds"]
    let claims := [
      "Each retained resident adapter has an edit.call in the original procedure scope. The adapter's concrete type arguments select the written handler through the linked method bindings",
      "Preflight selects a whole-buffer element, an element relative to the child window, an occupied sparse slot, a cell's resident at index zero, a fixed-array element or a decoded typed-view row. A missing element or malformed row refuses before invoking the handler. It releases live captures omitted on refusal in reverse formal order and preserves the remaining arguments and provider state. When every live capture is retained, memory is unchanged",
      "A present element reaches one handler call with the selected value followed by the original state columns. On either ordinary exit the owner receives the handler's returned row, with the same status, index, forwarded state, memory effects and provider state. A typed view writes the returned fields into the selected bytes before releasing the snapshot",
      "A fault from the handler retains its reason and host effects. The wrapper unwinds the saved frame, skipping ordinary resident writeback"]
    let assumptions := [
      "Named edit.call requests in the retained source declarations before exclusive-slice expansion and specialization, with resolved handler and owner representation",
      "A frame occupancy certificate for the wrapper, typed input slots and conforming provider replies in the serial Reference machine",
      "Representable live buffer length, child bounds within that length, positive sparse live count whenever an occupied slot exists"]
    let proof := ProofReport.proved (theorems.map ("Vive.Compiler.Correspondence.ResidentEdit." ++ ·)) claims assumptions
    [("sourceResidentEdit",ProofReport.counted proof [("workers",encode workers)])]

end Vive.Compiler.Correspondence.ResidentEdit
