-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Direct
import ViveProofs.Diagnostics.KeySources.Library

/-! VC-018. A key-generated fault belongs to the parsed library declaration at the same PC. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

theorem Derived.source {name : Naming} (r : Derived lib rs name request out) :
    Direct (name request.1 request.2) out ∨ ∃ d ∈ lib.procs, out = worker (name request.1 request.2) d := by
  cases r with
  | owned k read ty _ => exact .inl (KeySources.owned ..)
  | pipeline => exact .inl (KeySources.pipeline ..)
  | integer k dom => exact .inl (KeySources.integer ..)
  | @record rec kind sym ts found =>
    have spelling_ : rec.name = sym := by simpa using List.find?_some found
    subst sym
    exact .inl (KeySources.record ..)
  | template kind ty found =>
    exact .inr ⟨_,List.mem_of_find?_eq_some found,rfl⟩

/-- Every selected worker has either the direct grammar or the exact
    body of the SDK declaration under its specialized symbol. -/
theorem source (run : Keys.generate records requests name = .ok out) (mem : q ∈ out) :
    (∃ request ∈ requests, Direct (name request.1 request.2) q) ∨
    ∃ lib, Vive.Frontend.fromFiles files = .ok lib ∧
      ∃ d ∈ lib.program.procs, ∃ symbol, q = worker symbol (Keys.recipe d) := by
  obtain ⟨req,member,role⟩ := (generated run).member mem
  rcases role.source with direct|⟨d,idx,eq⟩
  · exact .inl ⟨req,member,direct⟩
  obtain ⟨lib,read,src,hit,rfl⟩ := recipeOrigin idx
  exact .inr ⟨lib,read,src,hit,_,eq⟩

/-- A generated fault must occur at the same PC in the parsed source. -/
theorem fault {i : Nat} (run : Keys.generate records requests name = .ok out) (mem : q ∈ out)
    (site : q.body[i]? = some line) (words : line.words = ["fault"]) :
    ∃ lib, Vive.Frontend.fromFiles files = .ok lib ∧ ∃ d ∈ lib.program.procs, ∃ symbol,
      q = worker symbol (Keys.recipe d) ∧ d.body[i]? = some line := by
  rcases source run mem with ⟨_,_,direct⟩ | ⟨lib,read,d,index,sym,rfl⟩
  · exact (direct.noFault site words).elim
  exact ⟨lib,read,d,index,sym,rfl,site⟩

end ViveProofs.Diagnostics.KeySources
