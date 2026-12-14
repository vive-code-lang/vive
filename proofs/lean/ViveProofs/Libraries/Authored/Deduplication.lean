-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Selection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Policy

/-! Match the policy methods selected for the caller's concrete type tuple
    with the callees seen at each decision and disposal instruction. -/
namespace ViveProofs.Libraries.Authored.Deduplication
open Vive.Core
open Reference.Library.VectorDedup
variable {lib : Inventory files}

structure Target (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (callee : Adjacent.Selected s.graph) where
  request : Query lib
  asked : lib.query name types = .ok request
  selected : Client.Installed s request
  called : selected.val.proc = callee.proc

def target (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (callee : Adjacent.Selected s.graph) : Result (Target s name types callee) :=
  match ask : lib.query name types with
  | .error err => .error err
  | .ok q => do
    let some ⟨selected,same_⟩ := s.link? q callee
      | throw s!"'{name}' does not select the worker at this call"
    return ⟨q,ask,selected,same_⟩

structure Filter (s : Client.Root lib.checked root) (name : String) (types : List Ty) where
  request : Query lib
  asked : lib.query name types = .ok request
  selected : Client.Installed s request
  body : Adjacent.Public s.graph selected.val.proc

def capture (s : Client.Root lib.checked root) (name : String) (types : List Ty) :
    Result (Filter s name types) :=
  match ask : lib.query name types with
  | .error err => .error err
  | .ok q => do
    let some entry := s.lookup? q | throw s!"'{root}' did not select this instance of '{name}'"
    let some body := Adjacent.public? s.graph entry.val.proc
      | throw s!"'{name}' does not match the adjacent worker"
    return ⟨q,ask,entry,body⟩

def Filter.handlers {s : Client.Root lib.checked root} (a : Filter s name types) := a.body.worker.cert.h

structure Mutable (s : Client.Root lib.checked root) (P S T : Ty) where
  entry : Filter s "vector_dedup_by_with_settlement" [P,S,T]
  decision : Adjacent.Mutable entry.handlers
  predicate : Target s "same_vector_dedup_items" [P,T] decision.predicate
  resident : Target s "settle_vector_dedup_value" [S,T] entry.handlers.dispose

def mutable (s : Client.Root lib.checked root) (P S T : Ty) : Result (Mutable s P S T) := do
  let entry ← capture s _ [P,S,T]
  let some decision := Adjacent.mutable? entry.handlers | throw "changed mutable predicate"
  return ⟨entry,decision,←target s _ [P,T] decision.predicate,←target s _ [S,T] entry.handlers.dispose⟩

end ViveProofs.Libraries.Authored.Deduplication
