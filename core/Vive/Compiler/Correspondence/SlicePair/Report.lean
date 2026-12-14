-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Caller
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.SlicePair
open JsonOutput (Value encode)

def report {v : Selection.Validation src linked graph named root} (c : Whole.Certificate catalog v) : List (String × Value) :=
  let workers := c.members.countP (fun w => (source? w.authored).isSome)
  if workers == 0 then [] else
  match certify c with
  | .error why => [("sourceSlicePair",ProofReport.unsupported graph root none why)]
  | .ok _ =>
    let theorems := ["Certified.member","Selected.correct","Selected.invocation","Request.grant_iff","Input.granted",
      "Pair.distinct","Worker.grants","Worker.refuses","Refused.miss","Miss.preserving","Disposal.fields","Worker.reply","Grant.invokes","Grant.fault","Worker.whole"]
    let claims := [
      "Each generated child adapter selects the concrete binding of its original procedure. Its public execution is equivalent to the specified preflight and callback for arbitrary serial providers",
      "A single window grants the requested count of residents starting at the requested offset from the parent. Both the offset and the extent must fit, including for an empty request",
      "A split grants adjacent windows at the requested cut. Both endpoints are legal. A cut past the current parent's length refuses before callback entry. A range pair must have ordered endpoints inside the current parent and satisfy separation in either order. Success grants both intervals in the written order, translated by the parent's base",
      "A refused grant leaves the provider state, backing and coordinates unchanged. It releases the live ordinary inputs omitted by the handler's physical refusal mask in reverse argument order. Each released slot becomes vacant and all other inputs stay in place. With no releases, memory is unchanged",
      "A valid grant invokes the selected handler with the backing, the absolute windows and the caller's state columns. Each ordinary reply retains the revised backing and state, original coordinates, handler status and all memory and provider effects. A fault propagates its reason and final states",
      "A whole-buffer range pair delegates to the nested form with origin zero and the complete buffer length. In a bounded parent each accepted interval lies inside the backing, and accesses to the two children address distinct residents"]
    let assumptions := [
      "Retained exclusive-slice declarations and target mappings, with the instantiated adapter in the selected Reference graph",
      "The adapter receives the owning buffer followed by the parent coordinates for a nested grant, the requested offset and count, cut or endpoints and each state slot in order",
      "Representable backing length and parent bounds within that length for the mathematical interval conclusions"]
    let proof := ProofReport.proved (theorems.map ("Vive.Compiler.Correspondence.SlicePair." ++ ·)) claims assumptions
    [("sourceSlicePair",ProofReport.counted proof [("workers",encode workers)])]

end Vive.Compiler.Correspondence.SlicePair
