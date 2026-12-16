-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Mode
import ViveProofs.CoreSyntax.Physical.Bytes.Operands

/-! All direct call modes use the same resolution for a token
    ending in .extent. Inputs check for ambiguous spellings. A
    writeback keeps the caller place at its original argument index. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Types (Each)
open Call (Direct direct_iff)

theorem direct_args (d : Direct op) :
    ByteFields.extentArgs ls record op args = ByteFields.extentArgs ls record "call" args := by
  have call_ : Vive.Source.Call.direct "call" := direct_iff.mpr (.inl (by simp))
  simp only [ByteFields.extentArgs,direct_iff.mpr d,call_,if_true]

theorem args_iff (d : Direct op) :
    ByteFields.extentArgs ls record op args = .ok out ↔ CallInputs ls record args out := by
  rw [adjust_iff]
  unfold Adjust
  rw [if_pos (direct_iff.mpr d)]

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
  have same (xs : List String) (previous : String) (no : ¬Needed xs) :
      Each (CallTerm ls record) (xs.zip (previous :: xs)) xs := by
    induction xs generalizing previous with
    | nil => exact .nil
    | cons x xs ih =>
      rw [needed_cons,not_or] at no
      refine .cons ?_ (ih x no.2)
      unfold CallTerm
      split
      · rfl
      · exact .unchanged no.1
  cases args with
  | nil => rfl
  | cons f xs =>
    refine ⟨_,same _ "" ?_,by rw [List.takeWhile_append_dropWhile]⟩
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

private theorem site {i : Nat} {xs : List String} {previous : String}
    (pair_ : Each (CallTerm ls record) (xs.zip (previous :: xs)) ys) (m : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧
      if (previous :: xs)[i]? = some "=>" then x = y else Extent ls record x y := by
  induction xs generalizing previous ys i with
  | nil => simp at m
  | cons w ws ih =>
    cases pair_ with
    | cons h tail =>
      cases i with
      | zero => cases m; exact ⟨_,rfl,by simpa [CallTerm] using h⟩
      | succ i => exact ih tail m

/-- The operand immediately after a forwarding marker. -/
abbrev Writeback (args : List String) (i : Nat) := ("" :: args.takeWhile actual)[i]? = some "=>"

theorem direct_site (d : Direct op) (ok : ByteFields.operands? ls record op (f :: args) = .ok out)
    (m : (args.takeWhile actual)[i]? = some x) :
    ∃ y, (out.getD (f::args))[i+1]? = some y ∧
      if Writeback args i then x = y else Extent ls record x y := by
  obtain ⟨after_,each,eq⟩ := inputs d ok
  obtain ⟨y,index,rel⟩ := site each m
  rw [←eq]
  exact ⟨y,by simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp index).1] using index,rel⟩

theorem direct_writeback (d : Direct op) (ok : ByteFields.operands? ls record op (f :: args) = .ok out)
    (m : (args.takeWhile actual)[i]? = some x) (dst : Writeback args i) :
    (out.getD (f::args))[i+1]? = some x := by
  obtain ⟨y,pos,kind⟩ := direct_site d ok m
  rw [if_pos dst] at kind
  rwa [kind]

theorem direct_record (d : Direct op) (ok : ByteFields.operands? ls record op (f :: args) = .ok out)
    (m : (args.takeWhile actual)[i]? = some x) (input : ¬Writeback args i)
    (owner : Owner x key) (seen : record key = .record) :
    Missing ls key ∧ (out.getD (f::args))[i+1]? = some x := by
  obtain ⟨y,pos,kind⟩ := direct_site d ok m
  rw [if_neg input] at kind
  cases kind with
  | plain no => exact (no ⟨key,owner⟩).elim
  | member own _ absent => exact ⟨owner.unique own ▸ absent,pos⟩
  | slot own no | literal own no _ =>
    rw [owner.unique own] at seen
    rw [seen] at no
    contradiction

theorem direct_clash {i : Nat} (d : Direct op) (m : (args.takeWhile actual)[i]? = some x)
    (input : ¬Writeback args i)
    (owner : Owner x key) (seen : record key = .record) (named : Layout ls key layout) :
    ByteFields.operands? ls record op (f :: args) ≠ .ok out :=
  fun ok => (direct_record d ok m input owner seen).1 layout named.mem named.1

end ViveProofs.CoreSyntax.Physical.Bytes
