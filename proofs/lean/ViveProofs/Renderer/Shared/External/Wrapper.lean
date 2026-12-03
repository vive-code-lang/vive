-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Export
import ViveProofs.Renderer.Shared.External.Execution
import ViveProofs.Renderer.Shared.Wrapper

/-! A complete public call through a provider includes the public
    preflight, all nested direct writes, the result local and the
    final store through the caller's output pointer. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service)
open Vive.C.Scalar.Shared.External (serve)

theorem export_eq (u : Vive.C.Export) (service : Service σ) (xs : List Int) (dst : Nat) (caller : Store)
    (fuel : Nat) (start : σ) (read : Worker.Resolver) :
    Shared.External.runExport u service xs dst caller fuel start read = Foreign.runExport u service xs dst caller fuel start read := by
  unfold Shared.External.runExport Foreign.runExport
  dsimp only
  cases u.unit.definitions.getLast?.bind Parser.parseAdapter with
  | none => rfl
  | some a =>
    simp only []
    cases read a.target with
    | none => rfl
    | some w =>
      simp only [serve]
      cases hit : a.start w xs caller with
      | error => rfl
      | ok values =>
        obtain ⟨same,bound⟩ := launched hit
        obtain ⟨paired,host⟩ := runs (texts := u.unit.definitions) (read := read) (st := start) (activated bound) service fuel
        exact Prod.ext (collected same paired) host

end ViveProofs.Renderer.Shared.External
