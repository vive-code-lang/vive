-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Compiler.Rendered.Request

/-! The grant names of one selected public worker table. A preview
    retains the C product of the request parameterized by exactly
    those names. Issuance still uses the host's own grant list. -/
namespace Vive.Compiler.Rendered
open Vive.Core

def Request.withGrants (r : Request) (names : List String) :=
  {r with options := {r.options with trusted := names}}

namespace Authority

def storage (p : Checked) : Result (List String) :=
  p.storageProviders.map StorageProvider.hostOrigins

/-- A symbolic obligation is attached only to reachable concrete
    procedures and their selected storage providers. -/
def required (p : Checked) : Result (List String) :=
  (storage p).map fun policy => Analysis.unique (p.procs.flatMap CheckedProc.providerGrants ++ policy)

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
