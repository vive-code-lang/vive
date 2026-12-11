-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Low

/-! Evidence for a complete isolated worker. Prefer exact storage.
    When the emitted C declares 32-bit locals, try the proof that
    relates them to the low bits of full logical words. -/
namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

inductive Body (q : CheckedProc) (w : Worker) where
  | exact (proof : Workers.Certificate q w)
  | projected (proof : Low.Certificate q w)

theorem Body.signature : Body q w → Workers.Signature q w
  | .exact proof => proof.signature
  | .projected proof => proof.signature

def Body.pcs : Body q w → List Nat
  | .exact proof => proof.pcs
  | .projected proof => proof.pcs

def Body.narrowed : Body q w → List Nat
  | .exact _ => []
  | .projected proof => proof.demand.locals

def certifyBody (q : CheckedProc) (w : Worker) : Result (Body q w) :=
  Workers.readFrame q w fun _ frame => do
    match Workers.certifyFrame frame with
    | .ok proof => return .exact proof
    | .error why =>
      if w.locals.any (·.ty == .u32) then
        if let .ok proof := Low.certifyFrame frame then return .projected proof.val
      throw why

abbrev BodyImage (p : Checked) (name symbol : String) (u : C.TranslationUnit) :=
  Image p name symbol u Body

def inspectBody (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (BodyImage p name symbol u) :=
  inspectWith certifyBody p name symbol u

end Vive.Core.Native.ScalarC
