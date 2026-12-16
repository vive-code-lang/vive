-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Mode
import ViveProofs.CoreSyntax.Physical.Bytes.Operands

/-! All direct call modes use the same resolution for a token
    ending in .extent. At every argument index a record field
    survives exactly even when a byte layout shares its name. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Types (Each)
open Call (Direct direct_iff)

theorem direct_args (d : Direct op) :
    ByteFields.extentArgs ls record op args = ByteFields.extentArgs ls record "call" args := by
  have call_ : Vive.Source.Call.direct "call" := direct_iff.mpr (.inl (by simp))
  simp only [ByteFields.extentArgs,direct_iff.mpr d,call_,Bool.true_or,if_true]

theorem args_iff (d : Direct op) :
    ByteFields.extentArgs ls record op args = .ok out ↔ CallInputs ls record args out := by
  rw [adjust_iff]
  unfold Adjust
  simp only [direct_iff.mpr d,Bool.true_or,if_true]

private theorem fields (d : Direct op) : ByteFields.fieldArgs? ls op args = .ok none := by
  have r := d.different "bytes.read" (by decide) (by decide)
  have w := d.different "bytes.write" (by decide) (by decide)
  unfold ByteFields.fieldArgs?
  split <;> first | contradiction | rfl

theorem direct_operands (d : Direct op) :
    ByteFields.operands? ls record op args = ByteFields.operands? ls record "call" args := by
  have call_ : Direct "call" := .inl (by simp)
  simp only [ByteFields.operands?,direct_args d,fields d,fields call_]

private theorem untouched (all : ¬Needed args) : CallInputs ls record args args := by
  have same (xs : List String) (no : ¬Needed xs) : Each (Extent ls record) xs xs := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [needed_cons,not_or] at no
      exact .cons (.unchanged no.1) (ih no.2)
  cases args with
  | nil => rfl
  | cons f xs =>
    refine ⟨_,same _ ?_,by rw [List.takeWhile_append_dropWhile]⟩
    rintro ⟨x,mem,ends_⟩
    rw [←List.takeWhile_append_dropWhile (l := xs) (p := actual)] at all
    exact all ⟨x,List.mem_cons_of_mem _ (List.mem_append_left _ mem),ends_⟩

theorem inputs (d : Direct op) (ok : ByteFields.operands? ls record op args = .ok out) :
    CallInputs ls record args (out.getD args) := by
  unfold ByteFields.operands? at ok
  split at ok
  · obtain ⟨_,first,ok⟩ := Vive.Core.Result.bind_ok ok
    rw [fields d] at ok
    cases ok
    exact (args_iff d).mp first
  · rename_i no
    rw [fields d] at ok
    cases ok
    exact untouched (fun h => no (needed_iff.mpr h))

private theorem site {i : Nat} {r : α → β → Prop} (pair_ : Each r xs ys) (m : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ r x y := by
  induction pair_ generalizing i with
  | nil => simp at m
  | cons h _ ih =>
    cases i with
    | zero => cases m; exact ⟨_,rfl,h⟩
    | succ i => exact ih m

theorem direct_site (d : Direct op) (ok : ByteFields.operands? ls record op (f :: args) = .ok out)
    (m : (args.takeWhile actual)[i]? = some x) :
    ∃ y, (out.getD (f::args))[i+1]? = some y ∧ Extent ls record x y := by
  obtain ⟨after_,each,eq⟩ := inputs d ok
  obtain ⟨y,index,rel⟩ := site each m
  rw [←eq]
  exact ⟨y,by simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp index).1] using index,rel⟩

theorem direct_record (d : Direct op) (ok : ByteFields.operands? ls record op (f :: args) = .ok out)
    (m : (args.takeWhile actual)[i]? = some x) (owner : Owner x key) (seen : record key = true) :
    (out.getD (f::args))[i+1]? = some x := by
  obtain ⟨y,pos,kind⟩ := direct_site d ok m
  have field : Extent ls record x x := .member owner seen
  rwa [Except.ok.inj (kind.read.symm.trans field.read)] at pos

end ViveProofs.CoreSyntax.Physical.Bytes
