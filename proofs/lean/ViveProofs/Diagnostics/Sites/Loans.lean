-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Lifetime

/-! A lifetime release identifies the source PC of the outgoing
    edge. Its operand list and release form agree with the plan. -/
namespace ViveProofs.Diagnostics.Sites.Loans
open Vive.Core Check.LoanLiveness

inductive Release (p : Plan) (loc : String) : Row → Prop where
  | end_ (mask : Nat) :
      Release p loc (.step (.endLoans (p.locals.filter mask.testBit)) 0 0,endLine p loc (p.locals.filter mask.testBit))
  | returned (i root : Nat) (found : p.lenders[i]? = some root) :
      Release p loc (.step (restore i root p.slots[root]!.ty p.slots[i]!.ty) 0 0,returnLine p loc i root)

theorem Release.location (h : Release p loc item) : item.2.location = loc := by cases h <;> rfl

theorem Release.op (h : Release p loc item) : ∃ op, item.1 = .step op 0 0 := by
  cases h <;> exact ⟨_,rfl⟩

theorem release (h : item ∈ releases p loc mask) : Release p loc item := by
  unfold releases at h
  split at h <;> try contradiction
  obtain rfl|other := List.mem_cons.mp h
  · exact .end_ _
  split at other <;> try contradiction
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp other
  obtain ⟨root,read_,rfl⟩ := Option.map_eq_some'.mp found
  exact .returned i root read_

theorem started (h : item ∈ steps callee quiet d code pc) :
    ∃ op y n, code[pc]! = .step op y n ∧ Release (plan callee quiet d code) d.body[pc]!.location item := by
  unfold steps chain at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i op y n at_
  refine ⟨op,y,n,at_,?_⟩
  rcases List.mem_append.mp h with a|b
  · exact release a
  split at b <;> try contradiction
  exact release b

inductive Origin (callee : Std.HashMap String Proc) (quiet : Std.HashSet String)
    (d : Proc) (code : Array Instr) (index : Nat) (item : Row) : Prop where
  | original (prior : (view code d.body)[index]? = some item)
  | inserted (pc : Nat) (op : Op) (yes no : Nat) (line : Line)
      (issued : code[pc]? = some (.step op yes no)) (parent : d.body[pc]? = some line)
      (slot : At (view code d.body) (steps callee quiet d code) pc index item)
      (action_ : Release (plan callee quiet d code) line.location item)

theorem atIndex {idx : Nat} (aligned : code.size = d.body.size)
    (found : (view (elaborate callee quiet d code).2 (elaborate callee quiet d code).1.body)[idx]? = some item) :
    Origin callee quiet d code idx item := by
  rw [(elaborated aligned callee quiet).2] at found
  rcases source found with kept|⟨pc,valid,hit⟩
  · exact .original kept
  obtain ⟨op,yes,no,ins,release_⟩ := started (List.mem_of_getElem? hit.2)
  have bound : pc < d.body.size := aligned ▸ valid
  rw [getElem!_pos code pc valid] at ins
  rw [getElem!_pos d.body pc bound] at release_
  exact .inserted pc op yes no _ (by rw [getElem?_pos code pc valid,ins]) (getElem?_pos d.body pc bound) hit release_

end ViveProofs.Diagnostics.Sites.Loans
