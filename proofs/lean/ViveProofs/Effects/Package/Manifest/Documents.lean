-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Origin
import ViveProofs.Effects.Package.Transport.Import

/-! Dependency loading checks every document and registers its
    decoded header by package origin. The last entry at each
    origin is the one its consumers can read. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (dependencies)
open ViveProofs.Surface.Rewrite (Ordered)
open Std (HashMap)
open Lean (Json)

def address? (doc : Json) : Option String := do
  return (← (doc.getObjValAs? String "package").toOption) ++ "/" ++ (← (doc.getObjValAs? String "module").toOption)

theorem address (run : Interface.fromApi doc = .ok m) : address? doc = some m.origin := by
  obtain ⟨mod,pkg⟩ := Transport.loaded_address run
  rw [address?,pkg,mod]
  rfl

def latest? (docs : List Json) (k : String) := docs.reverse.find? (fun j => address? j == some k)

theorem latest_cons : latest? (j::js) k = (latest? js k).or (if address? j = some k then some j else none) := by
  by_cases yes : address? j = some k <;> simp [latest?,yes]

private theorem found (rows : Ordered (fun j m => Interface.fromApi j = .ok m) docs mods) (hit : latest? docs k = some doc) :
    ∃ m, Interface.fromApi doc = .ok m ∧ m.origin = k := by
  obtain ⟨m,_,load⟩ := rows.arrays.mem_left (show doc ∈ docs.toArray by
    have := List.mem_of_find?_eq_some hit
    simpa using this)
  have match_ := List.find?_some hit
  have same : address? doc = some k := beq_iff_eq.mp match_
  exact ⟨m,load,Option.some.inj ((address load).symm.trans same)⟩

private def decoded (j : Json) := (Interface.fromApi j).toOption

private theorem scan {ks : List Json} {mods : List Interface} (rows : Ordered (fun j m => Interface.fromApi j = .ok m) ks mods)
    (s : Scope) (k : String) :
    (mods.foldl (fun s x => s.add x false) s).modules[k]? = ((latest? ks k).bind decoded).or s.modules[k]? := by
  induction ks generalizing mods s with
  | nil =>
    have eq : mods = [] := by simpa [Ordered] using rows.1.symm
    simp [eq,latest?]
  | cons x xs ih =>
    cases mods with
    | nil => simp [Ordered] at rows
    | cons y ys =>
      obtain ⟨read,rest⟩ := Ordered.cons.mp rows
      rw [List.foldl_cons,ih rest,latest_cons,address read]
      cases got : latest? xs k with
      | none => by_cases eq : y.origin = k <;> simp [Scope.add,Id.run,HashMap.getElem?_insert,eq,decoded,read,Except.toOption]
      | some j =>
        obtain ⟨m,load,_⟩ := found rest got
        simp [decoded,load,Except.toOption]

theorem registered_docs (pass : dependencies docs = .ok s) (k : String) (m : Interface) :
    s.modules[k]? = some m ↔ ∃ doc, latest? docs k = some doc ∧ Interface.fromApi doc = .ok m := by
  obtain ⟨_,order,rfl⟩ := imported pass
  rw [scan order]
  have initial : ({} : Scope).modules[k]? = none := by simp
  rw [initial]
  cases got : latest? docs k with
  | none => simp
  | some doc => cases read : Interface.fromApi doc <;> simp [decoded,read,Except.toOption]

theorem decode (pass : dependencies docs = .ok s) (hit : latest? docs k = some doc) :
    ∃ m, Interface.fromApi doc = .ok m ∧ m.origin = k := by
  obtain ⟨_,order,_⟩ := imported pass
  exact found order hit

end ViveProofs.Effects.Package.Manifest
