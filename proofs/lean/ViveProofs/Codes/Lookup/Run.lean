-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Hash
import ViveProofs.Codes.Lookup.Bisect

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

section

variable (k : Kernel p q) (a : Input)

private theorem Kernel.pickBucket (filled : 0 < a.len) (fit : a.len ≤ k.longest.toNat) (s : Locals) :
    Ends k a 15 (s.keyed a k.mask) (query k.image a.data) := by
  let key := a.key k.mask
  have len : a.data.length = a.len := contents_length
  have result : query k.image a.data = (do
      let lo ← k.buckets.words[key.toNat]?
      let hi ← k.buckets.words[(key+1).toNat]?
      search k.image a.data lo.toNat hi.toNat) := by
    simp [query,bucket,guard,Option.bind_assoc,len,Layout.image,filled,fit,key,Input.key]
  rw [result]
  refine k.write (k.form.site 15) 36 key rfl ?_
  refine k.fetch k.buckets (k.form.site 16) key rfl (fun _ => rfl) ?_
  cases h₁ : k.buckets.words[key.toNat]? with
  | none => exact k.refuse
  | some lo =>
    refine k.write (k.form.site 17) 4 lo.toNat.toUInt64 ?_ ?_
    · rw [show lo.toNat.toUInt64 = lo by simp]
      rfl
    refine k.write (k.form.site 18) 22 (key+1) rfl ?_
    refine k.write (k.form.site 19) 37 (key+1) rfl ?_
    refine k.fetch k.buckets (k.form.site 20) (key+1) rfl (fun _ => rfl) ?_
    cases h₂ : k.buckets.words[(key+1).toNat]? with
    | none => exact k.refuse
    | some hi =>
      refine k.write (k.form.site 21) 5 hi.toNat.toUInt64 ?_ ?_
      · rw [show hi.toNat.toUInt64 = hi by simp]
        rfl
      rw [←Array.getElem?_toList] at h₁ h₂
      exact k.rebase (k.bisect a filled _ _ (k.bound _ (List.mem_of_getElem? h₁))
        (k.bound _ (List.mem_of_getElem? h₂))) rfl

private theorem Kernel.enter (s : Locals) : Ends k a 0 s (query k.image a.data) := by
  have len : a.data.length = a.len := contents_length
  refine k.write (k.form.site 0) 2 a.n rfl ?_
  refine k.natLt (k.form.site 1) (left := 0) (right := a.len) (by decide) a.sized rfl rfl ?_ ?_
  · intro filled
    refine k.branch (k.form.site 2) (a.n ≤ k.longest) rfl ?_ ?_
    · intro small
      have fit := UInt64.le_iff_toNat_le.mp small
      rw [a.size] at fit
      exact k.hash a filled (k.pickBucket a filled fit) s
    · intro excessive
      rw [UInt64.le_iff_toNat_le,a.size] at excessive
      have miss : query k.image a.data = none := by simp [query,bucket,guard,Option.bind_assoc,Layout.image,len,excessive]
      rw [miss]
      exact k.refuse
  · intro empty
    have miss : query k.image a.data = none := by simp [query,bucket,guard,Option.bind_assoc,len,empty]
    rw [miss]
    exact k.refuse

/-- Every input terminates. The caller gets the original borrowed
    descriptor, the tag or vacancy, and exactly the original memory. -/
theorem Kernel.run :
    let result := query k.image a.data
    ∃ fuel, Library.Returns p a.policy fuel (Machine.frame q (answer a.view none)) a.mem
      result.isSome (answer a.view result) a.mem := by
  have init : answer a.view none ++ Array.replicate 41 none = slots a (fun _ => none) := by
    apply Array.toList_inj.mp
    simp [answer,slots,List.replicate_succ]
  simp only [Machine.frame,entry_vacant_locals k.form.vacant,init]
  exact k.enter a (fun _ => none)

end

/-- The returned argument prefix and the complete final memory from an
    execution with ample fuel. -/
def Returns (p : Checked) (q : CheckedProc) (a : Input) (out : Option UInt64) : Prop :=
  ∃ fuel, Library.Returns p a.policy fuel (Machine.frame q (answer a.view none)) a.mem
    out.isSome (answer a.view out) a.mem

/-- Any completed run, at any fuel, has the same public observation. -/
theorem Returns.observed (h : Returns p q a out)
    (run_ : Machine.exec p a.policy fuel (Machine.frame q (answer a.view none)) [] a.mem = .ok (stop,m)) :
    ∃ fields, stop = .returned out.isSome fields ∧ m = a.mem ∧ Library.Prefix (answer a.view out) fields := by
  obtain ⟨n,fields,run',pref⟩ := h
  have eq := (Library.more run_ (Nat.le_max_left fuel n)).symm.trans (Library.more run' (Nat.le_max_right fuel n))
  obtain ⟨result,final_⟩ := Prod.mk.inj (Except.ok.inj eq)
  exact ⟨fields,result,final_,pref⟩

theorem Returns.unique (h : Returns p q a out) (h' : Returns p q a out') : out = out' := by
  obtain ⟨i,x,read,pref⟩ := h
  obtain ⟨j,y,read',pref'⟩ := h'
  have eq := (Library.more read (Nat.le_max_left i j)).symm.trans (Library.more read' (Nat.le_max_right i j))
  have same : x = y := (Machine.Stop.returned.inj (Prod.mk.inj (Except.ok.inj eq)).1).2
  subst y
  have field := (pref.read 1 (by simp [answer])).symm.trans (pref'.read 1 (by simp [answer]))
  change out.map Value.word = out'.map Value.word at field
  cases out <;> cases out' <;> simp_all

theorem Kernel.returns_iff (k : Kernel p q) (a : Input) :
    Returns p q a out ↔ query k.image a.data = out :=
  ⟨fun h => Returns.unique (k.run a) h, fun e => e ▸ k.run a⟩

end ViveProofs.Codes.Lookup
