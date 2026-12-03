-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Fixed
import ViveProofs.Scheduling.Admission.Order.Read
import Vive.Surface.Concurrency.Admission

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Denials resolveText resolveFiles)
open Vive.Surface.Concurrency (checkedStatements scopes scope)
open ViveProofs.Expressions
open Order (Rank owners)

/-- Extract the names of the single authored scope in order of
    launch, retaining each observable binder's original spelling. -/
def observations (front : Vive.Surface.Frontend) (name : String) : Result Denials := do
  let some fn := front.checked.functions.find? (·.decl.name.text == name) | throw s!"missing scope parent '{name}'"
  let some body := checkedStatements fn | throw "missing parent statements"
  let [(token,block)] := (body.flatMap scopes).toList | throw "expected one lexical task scope"
  let plan ← scope fn.path token block
  return plan.children.toList.map (fun job => (token.text,job.name.text))

def options (p : Checked) := none :: (owners p).map some

def identify (keys : Denials) (rank : Rank) (owner : String) := keys[keys.length - rank owner 0]!

abbrev covers (p : Checked) (keys : Denials) (rank : Rank) :=
  ∀ key ∈ keys, key ∈ (owners p).map (identify keys rank)

def skipped (keys : Denials) (rank : Rank) (id : Option String) := (id.map (identify keys rank)).toList

abbrev Version (c : Views.Certificate src compiled root target) (keys : Denials) (rank : Rank) (id : Option String) :=
  Instance c (skipped keys rank id) id.toList

private def checkChoices (c : Views.Certificate src compiled root target) (keys : Denials) (rank : Rank) :
    (names : List (Option String)) → Result (∀ name ∈ names, Version c keys rank name)
  | [] => .ok (fun _ mem => (List.not_mem_nil mem).elim)
  | x::xs => do
    let cert ← certify c (skipped keys rank x) x.toList
    let tail ← checkChoices c keys rank xs
    return fun id in_ => if eq : id = x then eq.symm ▸ cert else tail id ((List.mem_cons.mp in_).resolve_left eq)

/-- Each case describes no denial or one denied observation.
    The order proof makes these cases exhaustive for a host. -/
structure Catalog (src : Result Vive.Surface.Frontend) (compiled : Result Checked) (root target : String) where
  original : Views.Certificate src compiled root target
  plan : Order.Plan original.graph
  keys : Denials
  parsed : observations original.front root = .ok keys
  unique : keys.Nodup
  count : plan.rank target 0 = keys.length
  covered : covers original.graph keys plan.rank
  instances : ∀ id ∈ options original.graph, Version original keys plan.rank id

def catalog (c : Views.Certificate src compiled root target) : Result (Catalog src compiled root target) :=
  match parsed : observations c.front root with
  | .error why => .error why
  | .ok keys => do
    let plan ← Order.validate c.graph
    if h : keys.Nodup ∧ plan.rank target 0 = keys.length ∧ covers c.graph keys plan.rank then
      let variants ← checkChoices c keys plan.rank (options c.graph)
      return ⟨c,plan,keys,parsed,h.1,h.2.1,h.2.2,variants⟩
    throw "the launch count or lexical names differ from the selected gates"

abbrev Text (text name : String) (target := name) := Catalog (resolveText text) (Vive.Compiler.fromSource text) name target
abbrev Files (files : Vive.Source.Files) (name : String) (target := name) :=
  Catalog (resolveFiles files) (Vive.Compiler.fromFiles files) name target

def certifyText (text name : String) (target := name) : Result (Text text name target) :=
  Views.certifyText text name target >>= catalog

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) : Result (Files files name target) :=
  Views.certifyFiles files name target >>= catalog

namespace Catalog
variable (c : Catalog src compiled root target)

abbrev worker := c.original.lexical.entry.proc
abbrev choices := options c.original.graph
abbrev caseKeys := skipped c.keys c.plan.rank

def memory (args : Vive.Compiler.Correspondence.Lexical.Borrowed.Actuals) (mem : Memory) :=
  ∀ i (yes : i ∈ c.choices), (c.instances i yes).memory args mem

theorem closed : Closed c.original.graph := Mask.closed [] (c.instances none List.mem_cons_self).parallel.closed

end Catalog

end ViveProofs.Scheduling.Admission
