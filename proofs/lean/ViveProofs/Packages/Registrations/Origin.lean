-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Registrations.Check
import ViveProofs.Packages.Registrations.Workers
import ViveProofs.Packages.Resolution.Local

/-! Recover the declaring file of an issued method binding. -/
namespace ViveProofs.Packages.Registrations.Origin
open Vive.Core Vive.Compiler.Package
open Packages.Resolution

def key : Methods.Binding → Registration
  | .tuple types _ => .exact types
  | .receiver t _ => .receiver t
  | .family n _ => .family n

/-- Every operation that accepts a binding has a type parameter. -/
theorem generic (ok : Authorizes rs scope b n item m dest) :
    m.params ≠ [] := by
  have owns := ok.owner
  obtain ⟨_,arity,_⟩ := ok.arguments
  unfold CanBind at owns
  split at owns
  · intro nullary
    have size : b.types.length + b.openArity = 0 := by simpa [nullary] using arity
    have nil : b.types = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil] at owns
  · exact owns.1

private theorem source_eq (ok : Supplies b dest i) (label : String) (policy : Bool) :
    Methods.registrar label policy (key i).first? = Methods.registrar label policy b.types.head? := by
  cases ok with
  | tuple => rfl
  | receiver _ _ nominal => simp [nominal,key,Registration.first?]
  | family _ _ shape => cases policy <;> simp [shape,key,Registration.first?,Methods.registrar]

def file (records : List Record) (m : Proc) : Methods.Registrar → Option String
  | .worker n => if n = m.name then some m.origin else none
  | .nominal n => (findDecl? records Record.name n).map (·.origin)

theorem issued (ok : Authorizes rs scope b n item m dest) :
    file rs m (Methods.registrar n (m.isMethod || m.policyDefault) (key item).first?)
      = some b.origin := by
  rw [source_eq ok.entry,←ok.name]
  have can := ok.owner
  unfold CanBind at can
  unfold Methods.registrar
  by_cases hp : (m.isMethod || m.policyDefault) = true
  · simp only [hp,↓reduceIte] at *
    cases head : b.types.head?
    · simp [head] at can
    · rename_i ty
      cases ty <;> simp [head,file] at * <;> try assumption
  · simp [hp,file] at *
    exact can.2.2.2.2

/-- Every newly linked implementation has a generic declaration and a
    source binding at the file recovered from its registration key. -/
theorem published (done : Methods.link p scope imports = .ok table) (unique : imports.Unique)
    (hit : Published table n item) (fresh : ¬Published imports n item) :
    ∃ b ∈ p.bindings, ∃ m dest, Authorizes p.records scope b n item m dest ∧ m.params ≠ [] ∧
      file p.records m (Methods.registrar n (m.isMethod || m.policyDefault) (key item).first?)
        = some b.origin := by
  obtain ⟨b,mem,m,dest,auth⟩ := ((authored_iff done unique).mp hit).resolve_right fresh
  exact ⟨b,mem,m,dest,auth,generic auth,issued auth⟩

/-- The merged policy index recovers the lexical issuer when one submitted
    worker has the authorized operation's name and role. -/
theorem retained (run : coalesce us = .ok g) (mem : w ∈ us.flatMap (·.members))
    (auth : Authorizes rs scope b n item m dest)
    (name : w.signature.name = n)
    (role : policyFlag w = (m.isMethod || m.policyDefault)) :
    file rs m (Check.owner (sharedPolicies g.members) n (key item)) = some b.origin := by
  have known := (coalesced_policy run mem).trans role
  rw [name] at known
  unfold Check.owner
  rw [known]
  exact issued auth

theorem domain (row : ProcedureBindings) (r : Registration) :
    r ∈ Check.keys row ↔ ∃ item, Offered row item ∧ key item = r := by
  unfold Check.keys
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro ((⟨⟨ts,t⟩,hit,same⟩ | ⟨⟨ty,t⟩,hit,same⟩) | ⟨⟨n,t⟩,hit,same⟩)
    · exact ⟨.tuple ts t,hit,same⟩
    · exact ⟨.receiver ty t,hit,same⟩
    · exact ⟨.family n t,hit,same⟩
  · rintro ⟨item,hit,same⟩
    cases item with
    | tuple ts t => exact .inl (.inl ⟨(ts,t),hit,same⟩)
    | receiver ty t => exact .inl (.inr ⟨(ty,t),hit,same⟩)
    | family n t => exact .inr ⟨(n,t),hit,same⟩

end ViveProofs.Packages.Registrations.Origin
