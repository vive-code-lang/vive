-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Direct
import ViveProofs.Diagnostics.KeySources.Library

/-! VC-018. A key-generated fault belongs to the parsed library declaration at the same PC. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

theorem Derived.source {name : Naming} {h : String → String} (r : Derived lib rs name h request out) :
    Direct (name request.1 request.2) out ∨ ∃ d ∈ lib.procs, Renamed d out (target name h request.1 request.2) := by
  cases r with
  | owned k read ty _ => exact .inl (KeySources.owned ..)
  | integer k dom => exact .inl (KeySources.integer ..)
  | @record rec kind sym ts found =>
    have spelling_ : rec.name = sym := by simpa using List.find?_some found
    subst sym
    exact .inl (KeySources.record ..)
  | template kind ty found =>
    exact .inr ⟨_,List.mem_of_find?_eq_some found,renamedWorker ..⟩

/-- Recover the actual parsed library for every generated worker.
    Direct workers have a fixed concrete vocabulary. Template and
    helper workers retain the concrete recipe and full body
    after renaming each call target. -/
theorem source (run : Keys.generate records requests name helpers = .ok out) (mem : q ∈ out) :
    ∃ lib, Vive.Frontend.fromFiles files = .ok lib ∧
      ((∃ request ∈ requests, Direct (name request.1 request.2) q) ∨
       ∃ d ∈ lib.program.procs, ∃ targets, Renamed (Keys.recipe d) q targets) := by
  rcases generated run with ⟨_,rfl⟩|⟨lib,read,all_⟩
  · simp at mem
  refine ⟨lib,read,?_⟩
  rcases all_.member mem with ⟨req,member,role⟩|⟨d,index,rfl⟩
  · rcases role.source with direct|⟨d,idx,mapping⟩
    · exact .inl ⟨req,member,direct⟩
    · obtain ⟨original,hit,rfl⟩ := List.mem_map.mp idx
      exact .inr ⟨original,hit,_,mapping⟩
  · obtain ⟨original,hit,rfl⟩ := List.mem_map.mp index
    exact .inr ⟨original,hit,_,renamedHelper ..⟩

/-- Every explicit fault in the generated closure occurs at the
    identical template PC in the compiler's structural-key library. -/
theorem fault {i : Nat} (run : Keys.generate records requests name helpers = .ok out)
    (mem : q ∈ out) (site : q.body[i]? = some line) (words : line.words = ["fault"]) :
    ∃ lib, Vive.Frontend.fromFiles files = .ok lib ∧ ∃ d ∈ lib.program.procs, ∃ names,
      Renamed (Keys.recipe d) q names ∧ d.body[i]? = some line := by
  obtain ⟨lib,read,kind⟩ := source run mem
  rcases kind with ⟨_,_,direct⟩ | ⟨d,index,names,h⟩
  · exact (direct.noFault site words).elim
  · exact ⟨lib,read,d,index,names,h,h.fault site words⟩

end ViveProofs.Diagnostics.KeySources
