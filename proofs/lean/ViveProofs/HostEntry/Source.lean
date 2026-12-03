-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RecordForms
import ViveProofs.HostEntry.Typed

/-! The declaration producer distinguishes borrowed host products from
    opaque owners and variants by their source keywords. -/
namespace ViveProofs.HostEntry

open Vive.Core Vive.Frontend

theorem host_products (forms : RecordForms rs) : HostProducts rs :=
  fun r hit => (forms r hit).view

theorem declarations_host_products (done : declarations modules = .ok decls) :
    HostProducts decls.program.records :=
  host_products (declaration_forms done)

theorem package_host_products (done : packageDeclarations modules imports = .ok (decls, headers)) :
    HostProducts decls.program.records :=
  host_products (package_forms done)

theorem HostProducts.perm (forms : HostProducts rs) (same : List.Perm ts rs) : HostProducts ts :=
  fun r hit => forms r (same.subset hit)

theorem HostProducts.lowered (forms : HostProducts p.records) (lower : lowerKeys p name = .ok g) :
    HostProducts g.declineAssembly.records := by
  have retained := forms.perm (lowerKeys_records lower)
  unfold Checked.declineAssembly
  exact retained

theorem module_products (done : Vive.Compiler.check modules = .ok p) : HostProducts p.records :=
  host_products (Vive.Compiler.module_forms done)

theorem file_products (done : Vive.Compiler.fromFiles files = .ok p) : HostProducts p.records :=
  host_products (Vive.Compiler.file_forms done)

theorem source_products (done : Vive.Compiler.fromSource text = .ok p) : HostProducts p.records :=
  host_products (Vive.Compiler.source_forms done)

end ViveProofs.HostEntry
