-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Body
import ViveProofs.Ownership.Termination.Propagation.Builtin
import ViveProofs.Ownership.Termination.Models.Erase
import ViveProofs.Ownership.Termination.Models.MapCursors
import ViveProofs.Ownership.Termination.Models.Delegation
import ViveProofs.Ownership.Termination.Models.Created
import ViveProofs.Ownership.Termination.Models.RingCursors
import ViveProofs.Ownership.Termination.Models.Set

/-!
# Inferring the required collection representations of a client

Each supplier offers a checked contract, or an unsatisfiable
precondition if its behavior is unresolved. A retained method
uses the contracts obtained at the preceding level. Its own
request profile and return profile are checked on the authored
protocol. The top-level theorem quantifies over every input
satisfying the returned list of explicit requirements.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

structure Proposed where
  inputs : List Requirement
  output : Bool → Shape

def Proposed.contract (p : Proposed) : Contract := ⟨shape p.inputs,p.output⟩

def model (at_ : Place) : Vive.Core.Ty → Option Requirement
  | .buf .word => some ⟨at_, vector⟩
  | .named "Deque" [.word] => some ⟨at_,ringModel⟩
  | .named "HashSet" [.word] => some ⟨at_,setModel⟩
  | .named "HashMap" [.word,.word] => some ⟨at_,mapModel⟩
  | .named "DequeIntoIter" [.word] => some ⟨at_,ringIterModel⟩
  | .named "DequeDrain" [.word] => some ⟨at_,ringDrainModel⟩
  | .named "HashMapIntoIter" [.word,.word] => some ⟨at_,tableIterModel⟩
  | .named "HashMapDrain" [.word,.word] => some ⟨at_,tableDrainModel⟩
  | .ref t => model (.deref at_) t
  | .word => some ⟨at_,"word"⟩
  | _ => none

def expect (src : Meaning) (key : String) (active : Nat → Bool) :=
  match src.suppliers.findProc? key with
  | none => []
  | some q => q.decl.args.zipIdx.filterMap fun (slot,i) =>
    if active i then model (.slot i) (slot : Vive.Core.Slot).ty else none

def owners (xs : List Requirement) := xs.filter (·.model != "word")

def proposals (src : Meaning) (name : String) (strong : Bool) : List Proposed :=
  let sig := src.program.contracts name
  let requirements := expect src name sig.input
  let inputs := [[],owners requirements,requirements].eraseDups
  let all := fun b => expect src name ((sig.exit b).active)
  let simple := fun (_ : Bool) => []
  let outputs := if strong then [shape ∘ all,shape ∘ owners ∘ all,simple] else [simple]
  outputs.flatMap fun post => inputs.map fun pre => ⟨pre,post⟩

def attempt (previous : Methods src represented) (name : String) (p : Proposed)
    (owned : (src.program.definition name).isSome) : Result (PLift (Claims src represented name p.contract)) := do
  let table := fun k => if k = name then unavailable src represented k p.output else previous k
  let ⟨proof⟩ ← read table name (shape p.inputs)
  return ⟨by
    have ok := proof.claimed owned
    have post : (table name).contract.output = p.output := by simp [table,unavailable,impossible]
    rw [post] at ok
    exact ok⟩

structure Accepted (src : Meaning) (name : String) where
  requirements : Proposed
  claims : Claims src represented name requirements.contract

private def tryEach (previous : Methods src represented) (owned : (src.program.definition name).isSome) :
    List Proposed → Result (Accepted src name)
  | [] => .error "missing representation contract"
  | p::ps =>
    match attempt previous name p owned with
    | .ok ⟨proof⟩ => .ok ⟨p,proof⟩
    | .error why => if ps.isEmpty then .error why else tryEach previous owned ps

private def memo (names : List String) (f : Methods src represented) : Methods src represented :=
  let table := Std.DHashMap.ofList (β := fun n => Thunk (Summary src represented n))
    (names.map fun n => ⟨n,Thunk.mk (fun _ => f n)⟩)
  fun n => match table.get? n with
    | some result => result.get
    | none => f n

theorem physical (quiet : ∀ a : Slots, a.size = (src.program.contracts name).width → QuietAt src.suppliers name a) :
    Implements src represented name empty :=
  fun args _ size => ⟨quiet args size,fun _ => emptySlots⟩

def workers (library : LibraryCheck) (src : Meaning) (quiet : Exact.Termination.Names (Quiet src.suppliers)) :
    Methods src represented := fun n =>
  match opaque_ : src.program.definition n with
  | some _ => unavailable src represented n
  | none =>
    match library src n with
    | some offer =>
      let strong := !((offer.contract.output true).isEmpty && (offer.contract.output false).isEmpty)
      if strong then ⟨offer.contract,offer.implements.claim opaque_⟩
      else match quiet n with
        | .ok ⟨proof⟩ => ⟨empty,(plain proof).claim opaque_⟩
        | .error _ => ⟨offer.contract,offer.implements.claim opaque_⟩
    | none =>
      match quiet n with
      | .ok ⟨proof⟩ => ⟨empty,(plain proof).claim opaque_⟩
      | .error _ =>
        match Propagation.prove src.suppliers n (src.program.contracts n).width with
        | .ok ⟨proof⟩ => ⟨empty,(physical proof).claim opaque_⟩
        | .error _ => unavailable src represented n

private def extend (previous : Methods src represented) (services : Methods src represented) : Methods src represented :=
  fun n =>
    if owned : (src.program.definition n).isSome then
      match tryEach previous owned (proposals src n true) with
      | .ok got => ⟨got.requirements.contract,got.claims⟩
      | .error _ => unavailable src represented n
    else services n

def hierarchy (names : List String) (services : Methods src represented) : Nat → Methods src represented
  | 0 => services
  | k+1 =>
    let lower := Thunk.mk (fun _ => hierarchy names services k)
    memo names (extend (fun n => lower.get n) services)

structure Certificate (src : Meaning) (name : String) where
  inputs : List Requirement
  settled : ∀ {σ} policy (oracle : Provider.Oracle σ) args mem host,
    Satisfies inputs args → ¬ src.diverges policy oracle name args mem host

theorem Certificate.normalized (c : Certificate src name) (h : c.inputs = []) : Normalized src name :=
  fun _ _ _ _ _ => c.settled _ _ _ _ _ (by simp [h,Satisfies])

theorem Certificate.source (proof : Certificate src name) (read : ViveProofs.Expressions.Resources.Text.read text name = .ok src)
    (ok : Satisfies proof.inputs args) : ¬ text.diverges policy oracle name args m host := by
  rintro ⟨_,hit,inf⟩
  cases Except.ok.inj (hit.symm.trans read)
  exact proof.settled _ _ _ _ _ ok inf

theorem Certificate.deployed (c : ViveProofs.Expressions.Resources.Certificate t input name target)
    (proof : Certificate c.meaning name) (valid : c.accepts args oracle) (ok : Satisfies proof.inputs args) :
    ¬ ViveProofs.Expressions.Resources.CompiledDiverges input target policy oracle args m host := by
  exact fun inf => proof.source c.read ok ((c.diverges_iff valid).mpr inf)

def contracts (library : LibraryCheck) (g : Meaning) (quiet : Exact.Termination.Names (Quiet g.suppliers)) :=
  let services := memo (g.suppliers.procs.map (·.decl.name)) (workers library g quiet)
  let names := g.declarations.entries.map Prod.fst
  hierarchy names services names.length

def certify (library : LibraryCheck) (g : Meaning) (name : String)
    (quiet : Exact.Termination.Names (Quiet g.suppliers)) : Result (Certificate g name) := do
  if owned : (g.program.definition name).isSome then
    let ⟨local_⟩ ← Termination.client g name
    let checked ← tryEach (contracts library g quiet) owned (proposals g name false)
    return ⟨checked.requirements.inputs,by
      intro σ policy oracle args mem host ok inf
      obtain ⟨_,_,path,called⟩ := local_.external.mp inf
      have fits : Input g represented name (shape checked.requirements.inputs) args :=
        ⟨agreed.mpr ok,fun bad => by simp [bad] at owned⟩
      exact checked.claims.reached owned fits path called⟩
  throw "missing source entry"

private def receiverModel (src : Meaning) (name : String) : Option String := do
  let q ← src.suppliers.findProc? name
  let arg ← q.decl.args.head?
  return (← model (.slot 0) arg.ty).model

def libraryOffer : LibraryCheck := fun src name =>
  let vectors := fun (_ : Unit) => vectorOffer src name <|> find Erasing.entries src name
  let maps := fun (_ : Unit) => find (Mapping.methods ++ Mapping.Iteration.entries) src name <|> Delegation.read src name
  let rings := fun (_ : Unit) => find (Rings.entries ++ Rings.Iteration.entries ++ Rings.Draining.entries) src name
  let sets := fun (_ : Unit) => find Keys.entries src name
  match receiverModel src name with
  | some "std.vector.Vector" => vectors ()
  | some "std.hashmap.Map" | some "std.hashmap.Drain" | some "std.hashmap.MapInto" => maps ()
  | some "std.deque.Deque" | some "std.deque.Drain" | some "std.deque.IntoIter" => rings ()
  | some "std.hashset.Set" => sets ()
  | _ => vectors () <|> maps () <|> rings () <|> sets ()

def check (src : Meaning) (name : String) : Result (Certificate src name) :=
  match certify libraryOffer src name (Termination.checkWorkers src.suppliers) with
  | .ok cert => .ok cert
  | .error e =>
    match Produced.discover src name with
    | some ⟨ok⟩ => .ok ⟨[],fun p oracle args m h _ => ok p oracle args m h⟩
    | none => .error e

end ViveProofs.Ownership.Termination.Models
