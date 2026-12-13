-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Bound
import ViveProofs.Cost.Cache.Rows

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Admission Result
open Vive.Compiler.Package (packageMemo)

private theorem resolved (given : Bare d) (made : resolveBody p scope methods d = .ok b) : Bare b.decl := by
  have leaf : b.decl.nativeLeaf = d.nativeLeaf := by
    have eq := congrArg Proc.nativeLeaf (resolveBody_contract made)
    unfold declaredContract at eq
    split at eq <;> exact eq
  cases at_ : d.nativeLeaf
  · exact .inl (leaf.trans at_)
  have empty : d.body = #[] ∧ d.isMethod = false := by rcases given with no | empty; rw [no] at at_; contradiction; exact empty
  simp only [resolveBody,at_,Option.isSome_some,Bool.true_or,↓reduceIte] at made
  repeat' split at made
  all_goals cases Except.ok.inj made; exact .inr empty

private theorem elaborated {b : Body} (good : Bare b.decl) : Bare (b.elaborate byName quiet).decl := by
  have leaf := congrArg Proc.nativeLeaf (b.elaborate_contract (callees := byName) (quiet := quiet))
  cases at_ : b.decl.nativeLeaf
  · exact .inl (leaf.trans at_)
  simpa [Body.elaborate,at_] using good

theorem entries {ds : List Proc} {inputs : Imports} {row : Row} (valid : ∀ d ∈ ds, Bare d)
    (done : (prepareBodies p ds scope methods inputs).check ds (some (packageMemo label saved)) except = .ok (procs,rows))
    (inside : row ∈ rows) : Bare row.member.checked.decl := by
  let batch := prepareBodies p ds scope methods inputs
  let calls := localCalls p ds scope methods inputs
  let read := fun d => (resolveBody p calls methods d).map (Body.elaborate batch.callees batch.withoutErr)
  have inputs_ : batch.resolved = ds.map read := by simp only [batch,read,prepareBodies,resolveBodies,calls,List.map_map,Function.comp_def]
  obtain ⟨rs,compiled,output⟩ := bind_ok done
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj output)
  obtain ⟨⟨sig,pending⟩,hit,choice⟩ := mapM_produced compiled inside
  change batch.cached _ sig pending = .ok row at choice
  have covered : pending ∈ batch.resolved := (List.of_mem_zip hit).2
  rw [inputs_] at covered
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp covered
  unfold read at choice
  cases ok : resolveBody p calls methods d <;> simp only [ok,Except.map] at choice
  · contradiction
  rw [(Cost.Cache.row_source choice).2.decl]
  exact elaborated (resolved (valid d m) ok)

theorem checked {row : Row} (given : Parsed p) (ok : checkPackage p supplied (packageMemo label saved) = .ok snap)
    (hit : row ∈ snap.rows) : Bare row.member.checked.decl := by
  obtain ⟨unit,_,_,run,rfl⟩ := prepared_output ok
  obtain ⟨b,bound,run⟩ := bind_ok run
  obtain ⟨⟨_,_⟩,rows,done⟩ := bind_ok run
  cases done
  exact entries (fun _ h => locals given bound h) rows hit

end ViveProofs.Packages.Codec.Issued
