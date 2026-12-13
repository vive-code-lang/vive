-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Intervals.Aliases
import Vive.Frontend.Linked

/-! The aliases in the linked source vocabulary come from parsed type expressions. Successful preparation preserves their range bounds in every cached template. -/
namespace ViveProofs.CoreSyntax.Types.Intervals
open Vive.Core Result
open Arithmetic (Representable)

open Vive.Frontend

def Sources (aliases : List Alias) := ∀ a ∈ aliases, Target a.rhs

theorem declared (ok : IntType.declared n spec = .ok ty) : Representable ty.storage := by
  unfold IntType.declared at ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    cases ok; exact full _
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp only [pure_bind,IntType.bounded] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    simp_all [Representable,IntType.storage]

private theorem raw (ok : parseAlias loc words = .ok a) : Target a.rhs := by
  unfold parseAlias at ok
  split at ok <;> try contradiction
  · obtain ⟨⟨_,_⟩,_,eq⟩ := bind_ok ok
    cases eq; exact .packedBytes
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    simp only [pure_bind] at ok
    split at ok <;> try contradiction
    obtain ⟨_,read,eq⟩ := bind_ok ok
    cases eq; exact .integer (declared read)
  · obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
    simp only [pure_bind] at ok
    split at ok <;> try contradiction
    obtain ⟨_,read,eq⟩ := bind_ok ok
    cases eq; exact parsed read

theorem assembled (start : Templates scope) (src : Sources aliases) (run : scope.bindAliases aliases = .ok out) :
    Templates out := by
  unfold TypeScope.bindAliases at run
  obtain ⟨ds,index,run⟩ := bind_ok run
  have defs := forIn_inv index Definitions (by simp [Definitions]) (by
    intro x mem s _ valid step
    simp only [pure_bind] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    intro name a hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit; exact src x mem
    exact valid _ _ hit)
  obtain ⟨_,loop,done⟩ := bind_ok run
  cases done
  apply forIn_inv loop Templates start
  intro x mem s _ valid step
  obtain ⟨_,visit,done⟩ := bind_ok step
  cases done
  exact visited defs (of_mapError visit) (src _ mem) valid

theorem prepare (src : Sources aliases) (run : TypeScope.prepare aliases records hosts = .ok out) : Templates out :=
  assembled (by simp [Templates,TypeScope.alias?]) src run

theorem vocabulary (read : Vive.Frontend.vocabulary files = .ok scope) : Templates scope.types := by
  obtain ⟨aliases,parsed_,read⟩ := bind_ok read
  have provided : Sources aliases := by
    intro a hit
    obtain ⟨_,_,ok⟩ := mapM_produced parsed_ hit
    exact raw (of_mapError ok)
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,table,read⟩ := bind_ok read
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  exact prepare provided table

end ViveProofs.CoreSyntax.Types.Intervals

