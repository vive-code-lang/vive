-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Program
import Vive.Compiler.Correspondence.Lexical.Services.Library

/-! Tie a result proof to the function's declared Surface type. The
    procedure result is read from the original type environment.
    Linking a supplier changes the implementation of a call and
    preserves the caller's declaration. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
open Core (Result)
open Borrowed (Declaration)

theorem Declaration.shape (read : Declaration.read types fn = .ok d) :
    Shape.read types fn.result = .ok d.body.result := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Result.bind_ok read
  obtain ⟨_,body,eq⟩ := Result.bind_ok rest
  cases eq
  unfold Procedure.fromParams at body
  split at body <;> try contradiction
  all_goals
    obtain ⟨_,_,next⟩ := Result.bind_ok body
    obtain ⟨shape,found,done⟩ := Result.bind_ok next
    obtain ⟨_,_,eq⟩ := Result.bind_ok done
    cases eq
    exact found

def declared (m : Surface.CheckedModule) (name : String) : Result Shape := do
  let some fn := findFunction m name | throw s!"missing signature '{name}'"
  Shape.read m.types fn.result

def retained (catalog : Catalog) (name : String) : Result Shape := do
  let .value src ← catalog.retained name | throw "expected a lexical value declaration"
  Shape.read src.types src.fn.result

theorem local_shape (found : Borrowed.Program.ofModule m name = some d) : declared m name = .ok d.decl.body.result := by
  obtain ⟨fn,_,hit,read,rfl⟩ := Borrowed.Program.ofModule_iff.mp found
  simp only [declared,hit]
  exact Declaration.shape read

theorem component_shape (user : Services.serviceName? name = none) (found : Borrowed.Program.components f env direct name = some d) :
    declared f.checked name = .ok d.decl.body.result := by
  unfold Borrowed.Program.components at found
  obtain ⟨_,hit,same⟩ := Borrowed.Program.includeLibrary_origin (n := name) (d := d)
    (p := Borrowed.Program.ofModule f.checked) (l := Services.Library.supplied f env direct) user found
  rw [←same]
  exact local_shape hit

theorem package_shape (found : (Borrowed.Program.catalog cat).supply imports name = some d) : retained cat name = .ok d.decl.body.result := by
  obtain ⟨_,orig,rfl⟩ := Borrowed.Program.supply_iff.mp found
  obtain ⟨src,sel,read,_⟩ := Borrowed.Program.retained orig
  unfold retained
  rw [sel]
  have out := Declaration.shape read
  exact out

def Holds (ann : Result Shape) (ws : Packet) := ∃ s, ann = .ok s ∧ s.contains ws

theorem Holds.scalar {d : Domain} (h : Holds (.ok (.atom d)) ws) :
    ∃ w, ws = [w] ∧ d.lower ≤ d.value w ∧ d.value w ≤ d.upper := by
  obtain ⟨_,eq,good⟩ := h
  cases eq
  have len : ws.length = 1 := Shape.size good
  rcases ws with _|⟨w,_|_⟩ <;> try {simp at len}
  exact ⟨w,rfl,Shape.atom_iff.mp good⟩

theorem Holds.outcome (h : Holds (Shape.read env (.result ok err)) ws) :
    ∃ a b, Shape.read env ok = .ok a ∧ Shape.read env err = .ok b ∧
      ((∃ value, a.contains value ∧ ws = Packet.pack (Shape.capacity [a,b]) 0 0 value) ∨
       (∃ fault, b.contains fault ∧ ws = Packet.pack (Shape.capacity [a,b]) 1 0 fault)) := by
  obtain ⟨_,read_,val⟩ := h
  change (do return Shape.choice [← Shape.read env ok, ← Shape.read env err]) = .ok _ at read_
  obtain ⟨a,left,rest⟩ := Result.bind_ok read_
  obtain ⟨b,right,done⟩ := Result.bind_ok rest
  cases done
  refine ⟨a,b,left,right,?_⟩
  rcases Propagation.cases_of_input (p := ⟨a,a,b⟩) val with ⟨v,valid,eq,_⟩|⟨v,valid,eq,_⟩
  · exact .inl ⟨v,valid,eq⟩
  · exact .inr ⟨v,valid,eq⟩

theorem Holds.source (h : Holds (declared m n) ws) :
    ∃ fn shape, findFunction m n = some fn ∧ Shape.read m.types fn.result = .ok shape ∧ shape.contains ws := by
  obtain ⟨shape,ok,valid⟩ := h
  unfold declared at ok
  split at ok
  · exact ⟨_,shape,by assumption,ok,valid⟩
  · contradiction

theorem Holds.package (h : Holds (retained cat n) ws) :
    ∃ src shape, cat.retained n = .ok (.value src) ∧ Shape.read src.types src.fn.result = .ok shape ∧ shape.contains ws := by
  obtain ⟨shape,ok,valid⟩ := h
  obtain ⟨original,cls,read⟩ := Result.bind_ok ok
  cases original
  case value => exact ⟨_,shape,cls,read,valid⟩
  case framed => contradiction

structure Contract (lookup : Lookup) (name : String) (declared : Result Shape) where
  checked : Certificate lookup name
  original : declared = .ok checked.fn.decl.body.result

theorem Contract.holds {read : Result Shape} {p : Borrowed.Program ch} (cert : Contract p.find name read) (done : p.produces name args mem (some ws) out) :
    Holds read ws := ⟨_,cert.original,cert.checked.domain done⟩

private def certify (lookup : Lookup) (result : String → Result Shape) (names : List String)
    (description : ∀ {name f}, Services.serviceName? name = none → lookup name = some f → result name = .ok f.decl.body.result) :
    (name : String) → Result (Contract lookup name (result name)) :=
  let proofs := group lookup names
  fun name => do
    if user : Services.serviceName? name = none then
      let p ← proofs.root name
      return ⟨p,description user p.found⟩
    throw "expected an authored value function"

def names (s : Surface.CheckedModule) := s.functions.toList.map (·.decl.name.text)

def module (s : Surface.CheckedModule) :=
  certify (Borrowed.Program.ofModule s).find (declared s) (names s) (fun _ => local_shape)

def components (front : Surface.Frontend) (env : Services.Declarations) (direct : Services.Direct := {}) :=
  certify (Borrowed.Program.components front env direct).find (declared front.checked) (names front.checked) component_shape

def imported (cat : Catalog) (imports : Contracts) :=
  certify ((Borrowed.Program.catalog cat).supply imports).find (retained cat) (cat.bodies.toList.map Prod.fst) (fun _ => package_shape)

end Results

end Vive.Compiler.Correspondence.Lexical
