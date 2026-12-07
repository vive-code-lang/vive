-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Bound
import ViveProofs.Cost.Cache.Rows
import Vive.Compiler.Package.Refinements

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Admission Result
open Vive.Compiler.Package (packageMemo refineMember)
open Diagnostics.Cache (obtainProc restored)
open Cost.Cache (refined)

def Preserves (refine_ : CheckedProc → Std.HashSet String → Result CheckedProc) :=
  ∀ q names r, refine_ q names = .ok r → r.decl = q.decl

theorem ordinary : Preserves (refineMember surface types) := by
  intro q names r ran
  unfold refineMember at ran
  repeat' first | split at ran | obtain ⟨_,_,ran⟩ := bind_ok ran
  all_goals cases Except.ok.inj ran; rfl

private def flags (d : Proc) := (d.nativeLeaf,d.floatFamily)

private theorem resolved (given : Form d) (made : resolveBody p scope methods d = .ok b) : Form b.decl := by
  have both : flags b.decl = flags d := by
    have eq := congrArg flags (resolveBody_contract made)
    unfold declaredContract at eq
    split at eq <;> exact eq
  obtain ⟨leaf,fmt⟩ := Prod.mk.inj both
  refine ⟨?_,fmt.trans given.resolved⟩
  cases at_ : d.nativeLeaf
  · exact .inl (leaf.trans at_)
  have empty : d.body = #[] ∧ d.isMethod = false := by rcases given.foreign with no | empty; rw [no] at at_; contradiction; exact empty
  simp only [resolveBody,at_,Option.isSome_some,Bool.true_or,↓reduceIte] at made
  repeat' split at made
  all_goals cases Except.ok.inj made; exact .inr empty

private theorem elaborated {b : Body} (good : Form b.decl) : Form (b.elaborate byName quiet).decl := by
  have both := congrArg flags (b.elaborate_contract (callees := byName) (quiet := quiet))
  obtain ⟨leaf,fmt⟩ := Prod.mk.inj both
  refine ⟨?_,fmt.trans good.resolved⟩
  cases at_ : b.decl.nativeLeaf
  · exact .inl (leaf.trans at_)
  simpa [Body.elaborate,at_] using good.foreign

private theorem cached_decl {c : Bodies} (preserved : Preserves f)
    (done : c.cached (packageMemo identity saved f) sig (.ok b) = .ok row) : row.member.checked.decl = b.decl := by
  rw [Cost.Cache.issued] at done
  cases ok : refined c saved f b <;> rw [ok] at done
  · contradiction
  cases done
  obtain ⟨q,got,ran⟩ := bind_ok ok
  refine (preserved _ _ _ ran).trans ?_
  unfold obtainProc at got
  cases hit : restored c (packageMemo "" saved f) b <;> rw [hit] at got
  · exact (Cost.Cache.source got).decl
  · cases got
    obtain ⟨_,_,rfl⟩ := Cost.Cache.restore_source hit
    rfl

theorem entries {ds : List Proc} {inputs : Imports} {row : Row} (preserved : Preserves f) (valid : ∀ d ∈ ds, Form d)
    (done : (prepareBodies p ds scope methods inputs).check ds (some (packageMemo label saved f)) except = .ok (procs,rows))
    (inside : row ∈ rows) : Form row.member.checked.decl := by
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
  rw [cached_decl preserved choice]
  exact elaborated (resolved (valid d m) ok)

theorem checked {row : Row} (given : Parsed p) (preserved : Preserves f) (ok : checkPackage p supplied (packageMemo label saved f) = .ok snap)
    (hit : row ∈ snap.rows) : Form row.member.checked.decl := by
  obtain ⟨unit,_,_,run,rfl⟩ := prepared_output ok
  obtain ⟨b,bound,run⟩ := bind_ok run
  obtain ⟨⟨_,_⟩,rows,done⟩ := bind_ok run
  cases done
  exact entries preserved (fun _ h => locals given bound h) rows hit

end ViveProofs.Packages.Codec.Issued
