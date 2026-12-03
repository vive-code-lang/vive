-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Agreement
import ViveProofs.Signatures.Diagnostics

/-! S-TOOL-002. The input is the logical JSON header obtained after ordinary
    package admission. `query_iff` characterizes successful requests,
    `malformed_required` covers required bodies even outside the selection,
    and `visible_agreement` relates two decoded headers. -/

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- Trace a public result to an original module in the supplied JSON map. -/
def Original (pkg : String) (pairs : List (String × Json)) (i : SignatureInfo) : Prop :=
  ∃ api m name, (m.origin,api) ∈ pairs ∧ Interface.fromApi api = .ok m ∧ m.package = pkg ∧
    Published m i ∧ i.file = m.origin ∧ i.name = qualified m name ∧ name ∉ m.privateFinalizers

/-- The compiler returns all and only the requested visible rows, sorted by
    qualified name. Every row retains its logical origin and publishes the
    specified fields. Its name is outside that module’s private finalizers. -/
theorem checked_report (ok : callableSignatures pkg logical request = .ok result) :
    ∃ pairs modules rows, jsonPairs logical = .ok pairs ∧ Loaded pairs modules ∧ Sorted rows ∧
      result = encode rows ∧ (∀ i, i ∈ rows ↔ Target pkg modules request i) ∧
      ∀ i ∈ rows, Original pkg pairs i ∧ ∃ kv, i.report = Json.mkObj kv ∧ Fields i kv := by
  obtain ⟨ms,rs,⟨pairs,read,checked⟩,ordered,eq,mem⟩ := report_rows ok
  refine ⟨pairs,ms,rs,read,checked,ordered,eq,mem,?_⟩
  intro i hi
  obtain ⟨⟨m,hm,root,decl⟩,_⟩ := (mem _).mp hi
  obtain ⟨api,hapi,load⟩ := checked.origin hm
  obtain ⟨k,name,priv,_⟩ := decl.named (coherent load)
  exact ⟨⟨api,m,k,hapi,load,root,decl,decl.origin.1,name,priv⟩,decl.compact⟩

end ViveProofs.Signatures
