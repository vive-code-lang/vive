-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Export
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Adapter.Transfer
import Vive.C.Scalar.Foreign.Program

/-! Invoke the public wrapper in a translation unit, resolving its
    private worker and synchronous providers by their C symbols. -/
namespace Vive.C.Scalar.Foreign

def runExport (u : C.Export) (provider : Service σ) (xs : List Int) (dst : Nat) (caller : Store)
    (fuel : Nat) (state : σ) (read : Worker.Resolver := Worker.resolve u.unit.definitions) : Status × σ :=
  let texts := u.unit.definitions
  match texts.getLast?.bind Parser.parseAdapter with
  | none => (.undefined,state)
  | some a =>
    match read a.target with
    | none => (.undefined,state)
    | some w =>
      match a.start w xs caller with
      | .error status => (status,state)
      | .ok initial =>
        let (result,final) := run texts provider fuel (.running w ⟨w.entry,initial⟩ [],state) read
        (a.finish dst caller result.view,final)

end Vive.C.Scalar.Foreign
