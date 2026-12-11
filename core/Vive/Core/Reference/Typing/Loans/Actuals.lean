-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Access
import Vive.Core.Reference.Typing.Loans.Publication
import Vive.Core.Reference.Typing.Loans.Writeback

/-! The callee's declaration names each source in its formal
    list. Substitution identifies the actual descriptor by its
    original ordinal. Window preflight leaves read descriptors
    at their original values. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {f : Frame} {d : Proc} {xs : List Nat} {s out : Slots} {i j : Nat} {dst : Slot} {src : Roots}

theorem actual_rule (target : g.callee name = some d) (read : Reads g f (.call name ts xs ws))
    (actual : xs[j]? = some i) (formal : d.args[j]? = some dst) : Formal g f d xs i dst := by
  have pair : (i,dst) ∈ xs.zip d.args := by
    apply List.mem_of_getElem? (i:=j)
    simp [List.zip,List.getElem?_zipWith,actual,formal]
  exact read.arguments target _ pair

theorem actual_read (app : Application g d [] xs ws) (atArg : xs[j]? = some i) (formal : d.args[j]? = some dst) :
    readType (g.ty i) = readType dst.ty := by
  have kind := (actual_type app atArg formal).1
  simp only [List.zip_nil_right,Disposal.subst_empty] at kind
  obtain eq | view := kind
  · rw [eq]
  obtain ⟨_ | _,a,b⟩ | ⟨_,a,b⟩ := Ty.sharedView_cases view <;> rw [a,b] <;> rfl

private theorem untouched {views : List (Nat × ByteView)} (outside : j ∉ views.map Prod.fst) :
    (restoreParents views s)[j]! = s[j]! := by
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,restoreParents_other]
  exact fun pair mem eq => outside (List.mem_map.mpr ⟨pair,mem,eq⟩)

theorem unwindowed (app : Application g d [] xs ws) (atArg : xs[j]? = some i)
    (formal : d.args[j]? = some dst) (kind : dst.ty.isWindow = false)
    (prep : prepareCall s xs ws = .ok (some (args,views))) :
    args[j]! = s[i]! ∧ (restoreParents views out)[j]! = out[j]! := by
  have from_ : j ∉ ws.map (·.position) := by
    intro bad
    have byte := (window_formal app bad formal).2
    simp [Ty.isWindow,byte] at kind
  obtain ⟨children,eq,chosen,saved⟩ := prepare_views prep
  constructor
  · rw [eq,untouched (by rwa [chosen])]
    simp only [CallInventory.value_eq_join,List.getElem?_toArray,List.getElem?_map,atArg,Option.map,Option.join,Option.bind,id]
  exact untouched (by rwa [saved,List.mem_reverse])

theorem SuppliedBy.actual (h : SuppliedBy d args dst v) (app : Application g d [] xs ws)
    (prep : prepareCall s xs ws = .ok (some (args,views))) (named : formalRoots d xs dst = some src) :
    Sources g s src.roots v := by
  obtain ⟨k,⟨slot,hit,_,kind,name,idx⟩,value⟩ := h
  have inside : k < xs.length := app.2.1.symm ▸ (List.getElem?_eq_some_iff.mp hit).1
  have actual := getElem?_pos xs k inside
  have old := (unwindowed (out:=s) app actual hit (read_window kind) prep).1
  refine ⟨xs[k],?_,(actual_read app actual hit).trans kind,old.symm.trans value⟩
  rw [origin_indices named]
  refine List.mem_map.mpr ⟨slot.name,name,?_⟩
  change (xs[index d slot.name]?).getD xs.length = _
  rw [idx,actual]; rfl

theorem Retains.call (sig : Signature (g.withProc d)) (app : Application g d [] xs ws)
    (callee : g.callee name = some d) (reads : Reads g f (.call name [] xs ws))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (kept : Same d args out)
    (member : dst ∈ d.args) (named : formalRoots d xs dst = some src) :
    Retains g s (restoreArgs (moveArgs s xs) xs (restoreParents views out)) src.roots := by
  intro j mem read
  have live := (reads.arguments callee).parents sig app.2.1 member named j mem
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,restored_descriptor app callee reads (read_loan read) live prep kept]

theorem restored_live [Resources] (app : Application g d [] xs ws)
    (callee : g.callee name = some d) (reads : Reads g f (.call name [] xs ws)) (seen : Realizes g f s)
    (prep : prepareCall s xs ws = .ok (some (args,views))) (kept : Same d args out)
    (read : readType (g.ty i)) (held : s[i]! = some v) :
    (restoreArgs (moveArgs s xs) xs (restoreParents views out))[i]! = some v := by
  by_cases mem : i ∈ xs
  · obtain ⟨j,actual⟩ := List.mem_iff_getElem?.mp mem
    have inside : j < d.args.length := app.2.1 ▸ (List.getElem?_eq_some_iff.mp actual).1
    have status := actual_live callee reads actual (getElem?_pos d.args j inside)
    have live := seen.presence status
    simp only [held,Option.isSome_some] at live
    rw [←live] at status
    simpa only [CallInventory.value_eq_join,restored_descriptor app callee reads (read_loan read) status prep kept] using held
  simpa only [CallInventory.value_eq_join,ReturnInventory.restore_moved,Range.restore_unpassed _ _ _ _ mem] using held

end Vive.Core.Reference.Typed.Loans
