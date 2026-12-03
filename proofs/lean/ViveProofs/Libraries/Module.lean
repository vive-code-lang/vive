-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Forwarding

/-! A complete module certificate covers every public function in the
    parsed declaration inventory and proves its specific operation. The
    client keeps every captured source document and the supplied provider. -/
namespace ViveProofs.Libraries
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}
open Vive.Core (Result)

structure Interface (Q : Type) (o : Supplied.Origin := .provider) where
  name : String
  forwarding : Bool
  range : Int × Int := Forwarding.fullWord
  operations : List Q
  covers : ∀ q, q ∈ operations
  root : Q → String
  Claim : Supplied.Snapshot o → Q → Type
  select : {s : Supplied.Snapshot o} → (q : Q) → Supplied.Translation s (root q) → Result (Claim s q)

def Interface.subject (spec : Interface Q o) (f : Forwarding s) := if spec.forwarding then f.client spec.range else s

structure Complete (s : Supplied.Snapshot o) (spec : Interface Q o) where
  forwarding : Forwarding s
  named : forwarding.moduleName = spec.name
  public_ : forwarding.names.Perm (spec.operations.map spec.root)
  checked : (q : Q) → spec.Claim (spec.subject forwarding) q

theorem Complete.exact {Q : Type} {spec : Interface Q o} (c : Complete s spec) (name : String) :
    (∃ d ∈ c.forwarding.unit.parsed.declarations.toList,
      d.isPublic = true ∧ d.name.text = name ∧ ∃ fn, d.value = .function fn) ↔
      ∃ q, spec.root q = name := by
  rw [←Forwarding.declared,c.public_.mem_iff,List.mem_map]
  constructor
  · rintro ⟨q,_,e⟩; exact ⟨q,e⟩
  · rintro ⟨q,e⟩; exact ⟨q,spec.covers q,e⟩

def Interface.collect {Q : Type} [DecidableEq Q] {P : Q → Type} (check : (q : Q) → Result (P q)) :
    (qs : List Q) → Result ((q : Q) → q ∈ qs → P q)
  | [] => pure (fun _ h => by contradiction)
  | k::ks => do
    let c ← check k
    let more ← Interface.collect check ks
    return fun q h => if e : k = q then e ▸ c else more q ((List.mem_cons.mp h).resolve_left (Ne.symm e))

def Interface.certify [DecidableEq Q] (spec : Interface Q o) (s : Supplied.Snapshot o) : Result (Complete s spec) := do
  let f ← Forwarding.parse s
  if named : f.moduleName = spec.name then
    let names := spec.operations.map spec.root
    if complete : f.names.Perm names then
      let select ← Supplied.prepare (spec.subject f)
      let verify := fun q => select (spec.root q) >>= spec.select q
      let checked ← collect verify spec.operations
      return ⟨f,named,complete,fun q => checked q (spec.covers q)⟩
    let missing := names.filter (!f.names.contains ·)
    let extra := f.names.filter (!names.contains ·)
    throw s!"{spec.name} public functions differ from the specification (missing {missing}, extra {extra})"
  throw s!"expected {spec.name}, received {f.moduleName}"

end ViveProofs.Libraries
