-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Request

/-! The grant names of one selected public worker table. A preview
    retains the C product of the request parameterized by exactly
    those names. Issuance still uses the host's own grant list. -/
namespace Vive.Compiler.Rendered
open Vive.Core

def Request.withGrants (r : Request) (names : List String) :=
  {r with options := {r.options with trusted := names}}

namespace Authority

def leaf (p : CheckedProc) :=
  match p.decl.nativeLeaf with
  | some (.linked w) => w.grants
  | some (.assembly _) => ["asm:" ++ p.decl.origin]
  | some (.region ..) => ["region:" ++ p.decl.origin]
  | some (.ambient _) => [p.decl.origin]
  | _ => []

def origins (p : CheckedProc) :=
  if p.decl.foreignSymbol.isSome then p.decl.origin :: leaf p else leaf p

def storage (p : Checked) : Result (List String) := do
  let some select := StorageProvider.required? p.records | return []
  let used ← select (p.procs.flatMap fun q => q.decl.slots.map (·.ty))
  return StorageProvider.hostOrigins used

/-- A symbolic obligation is attached only to reachable concrete
    procedures and their selected storage providers. -/
def required (p : Checked) : Result (List String) :=
  (storage p).map fun policy => (p.procs.flatMap origins ++ policy).eraseDups

structure Preview (r : Request) (input graph : Checked) (root : String) where
  names : List String
  needs : required graph = .ok names
  product : C.Export
  checked : (r.withGrants names).emit input root = .ok product

def preview (r : Request) (input graph : Checked) (root : String) (needs : required graph = .ok names) :
    Result (Preview r input graph root) :=
  match hit : (r.withGrants names).emit input root with
  | .error why => .error why
  | .ok product => .ok ⟨names,needs,product,hit⟩

def inspect (r : Request) (input graph : Checked) (root : String) : Result (Preview r input graph root) :=
  match h : required graph with
  | .error why => .error why
  | .ok _ => preview r input graph root h

end Authority
end Vive.Compiler.Rendered
