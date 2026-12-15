-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Network

/-! The solver finds the greatest set of supported formals. A candidate
    set justifies each member by one rule with all premises in that
    set. This admits cycles and alternatives, including empty premises. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

def supports (rs : Rows) (on : Active) (k : Edge) := ∃ i, on i ∧ Produces rs i k

def Applies (rs : Rows) (p : Available) (i : Nat) := ∀ k, Needs rs i k → p k

def Justified (rs : Rows) (p : Available) := supports rs (Applies rs p)

def Candidate (rs : Rows) (p : Available) := ∀ k, p k → Justified rs p k

def Greatest (rs : Rows) (k : Edge) := ∃ p, Candidate rs p ∧ p k

theorem candidate (rs : Rows) : Candidate rs (Greatest rs) := by
  rintro k ⟨p,c,mem⟩
  obtain ⟨i,all,rule⟩ := c k mem
  exact ⟨i,fun x h => ⟨p,c,all x h⟩,rule⟩

theorem greatest_iff : Greatest rs k ↔ Justified rs (Greatest rs) k := by
  refine ⟨candidate rs k,fun good => ⟨Justified rs (Greatest rs),?_,good⟩⟩
  rintro _ ⟨i,all,rule⟩
  exact ⟨i,fun x h => candidate rs x (all x h),rule⟩

private def live (a : Array Bool) (i : Nat) : Prop := a[i]?.getD false
private abbrev Enabled (rs : Rows) (a : Array Bool) := supports rs (live a)

private theorem flag (mask : Array Bool) (i : Nat) : mask[i]! ↔ live mask i := by
  by_cases b : i < mask.size
  · rw [getElem!_pos mask i b]; simp [live,b]
  · simp [live,getElem!_neg mask i b,getElem?_neg mask i b]

private theorem erased (a : Array Bool) (i j : Nat) :
    live (a.setIfInBounds i false) j ↔ j ≠ i ∧ live a j := by
  by_cases eq : i = j
  · subst j; by_cases b : i < a.size <;> simp [live,b]
  · simp [live,eq,Ne.symm eq]

private structure Invariant (rs : Rows) (a : Array Bool) (todo : List Nat) : Prop where
  size : a.size = rs.size
  waiting : ∀ i, live a i → ∀ k, Needs rs i k → Enabled rs a k ∨ i ∈ todo
  intact : ∀ i, i < rs.size → Applies rs (Greatest rs) i → live a i
  lost : ∀ i ∈ todo, ¬Applies rs (Greatest rs) i

def Solution (rs : Rows) (kept : Array Bool) :=
  kept.size = rs.size ∧ ∀ i, i < rs.size → (kept[i]! ↔ Applies rs (Greatest rs) i)

private theorem initial (h : Built g rs) :
    Invariant rs (Array.replicate rs.size true) g.missing.flatten := by
  refine ⟨by simp,?_,fun i b _ => by simp [live,b],?_⟩
  · intro i _ k dep
    by_cases found : ∃ j, Produces rs j k
    · obtain ⟨j,hit⟩ := found
      exact .inl ⟨j,by simp [live,hit.bound],hit⟩
    · exact .inr (h.missing.mpr ⟨k,dep,by simpa using found⟩)
  · intro i queued claimed
    obtain ⟨k,dep,miss⟩ := h.missing.mp queued
    obtain ⟨j,_,rule⟩ := candidate _ k (claimed k dep)
    exact miss j rule

private theorem Invariant.finished (h : Invariant rs a []) : Solution rs a := by
  have permit (i) (hi : live a i) : Applies rs (Enabled rs a) i :=
    fun k edge => (h.waiting i hi k edge).resolve_right (by simp)
  have ok : Candidate rs (Enabled rs a) := by
    rintro k ⟨i,alive,rule⟩
    exact ⟨i,permit i alive,rule⟩
  refine ⟨h.size,fun i self => ⟨?_,fun t => (flag _ _).mpr (h.intact _ self t)⟩⟩
  exact fun on _ e => ⟨_,ok,permit _ ((flag _ _).mp on) _ e⟩

private theorem Invariant.skip (h : Invariant rs a (i :: more)) (off : ¬live a i) :
    Invariant rs a more := by
  refine ⟨h.size,?_,h.intact,fun j mem => h.lost j (by simp [mem])⟩
  intro j on k dep
  have ne : j ≠ i := fun e => off (e ▸ on)
  simpa [ne] using h.waiting j on k dep

private theorem Invariant.remove (h : Invariant rs a (i :: more)) (made : Produces rs i k)
    (wake : ∀ j, j ∈ ps ↔ Needs rs j k ∧ ¬ Enabled rs (a.setIfInBounds i false) k) :
    Invariant rs (a.setIfInBounds i false) (ps ++ more) := by
  let rest := a.setIfInBounds i false
  have keep (j) (lt : j < rs.size) (ok : Applies rs (Greatest rs) j) : live rest j :=
    (erased a i j).mpr ⟨fun e => h.lost i (by simp) (e ▸ ok),h.intact j lt ok⟩
  refine ⟨by simp [h.size],?_,keep,?_⟩
  · intro j on v dep
    obtain ⟨ne,old⟩ := (erased a i j).mp on
    rcases h.waiting j old v dep with ⟨n,live_,r⟩ | m
    · by_cases eq : n = i
      · subst n
        cases made.unique r
        by_cases valid : Enabled rs rest k
        · exact .inl valid
        · exact .inr (List.mem_append_left _ ((wake _).mpr ⟨dep,valid⟩))
      · exact .inl ⟨n,(erased a i n).mpr ⟨eq,live_⟩,r⟩
    · exact .inr (List.mem_append_right _ ((List.mem_cons.mp m).resolve_left ne))
  · intro j m ok
    rcases List.mem_append.mp m with new | old
    · obtain ⟨dep,none_⟩ := (wake j).mp new
      obtain ⟨n,valid,r⟩ := candidate _ k (ok k dep)
      exact none_ ⟨n,keep n r.bound valid,r⟩
    · exact h.lost j (by simp [old]) ok

private structure Table (rs : Rows) (g : Network) (a : Array Bool) : Prop where
  keys : g.keys = rs.map Prod.fst
  back : Back rs g.dependents
  forward : ∀ k j, live a j → (j ∈ g.produces.getD k [] ↔ Produces rs j k)

private theorem suffix (xs : List Nat) (a : Array Bool) :
    let rest := surviving a xs
    (rest.isEmpty ↔ ¬∃ j ∈ xs, live a j) ∧ ∀ j, live a j → (j ∈ rest ↔ j ∈ xs) := by
  induction xs with
  | nil => simp [surviving]
  | cons i xs ih =>
    cases h : a[i]?.getD false
    · simp only [surviving,h,Bool.false_eq_true,if_false]
      have no : ¬live a i := by simp [live,h]
      refine ⟨by simpa [no] using ih.1,?_⟩
      intro j yes
      have ne : j ≠ i := fun e => no (e ▸ yes)
      simpa [ne] using ih.2 j yes
    · have yes : live a i := h
      simp [surviving,h,yes]

private theorem step (inv : Invariant rs a (i :: js ++ qs.flatten)) (h : Table rs g a) (on : live a i)
    (out : g.notify (a.setIfInBounds i false) i (js::qs) = (next,queue)) :
    Table rs next (a.setIfInBounds i false) ∧
      Invariant rs (a.setIfInBounds i false) queue.flatten := by
  let kept := a.setIfInBounds i false
  let k := g.keys[i]!
  let ids := g.produces.getD k []
  let rest := surviving kept ids
  have bound : i < rs.size := by
    by_cases ok : i < a.size
    · simpa [inv.size] using ok
    · simp [live,getElem?_neg a i ok] at on
  have key : k = rs[i].1 := by simp [k,h.keys,getElem!_def,bound]
  have made : Produces rs i k := ⟨rs[i].2,by simp [key,bound]⟩
  have fwd x j (m : live kept j) := h.forward x j ((erased a i j).mp m).2
  have empty : rest.isEmpty ↔ ¬Enabled rs kept k := by
    rw [(suffix ids kept).1]
    apply not_congr
    exact ⟨fun ⟨j,m,t⟩ => ⟨j,t,(fwd k j t).mp m⟩,fun ⟨j,t,m⟩ => ⟨j,(fwd k j t).mpr m,t⟩⟩
  change (if rest.isEmpty then (g,g.dependents.getD k [] :: js::qs)
    else ({g with produces := g.produces.insert k rest},js::qs)) = _ at out
  split at out
  · rename_i yes
    cases out
    refine ⟨⟨h.keys,h.back,fwd⟩,inv.remove made (fun j => ?_)⟩
    rw [h.back k j]
    exact (and_iff_left (empty.mp yes)).symm
  · rename_i no
    cases out
    refine ⟨⟨h.keys,h.back,?_⟩,inv.remove (ps := []) made (fun j => ?_)⟩
    · intro key j m
      by_cases same : k = key
      · subst key
        simpa [Std.HashMap.getD_insert] using ((suffix ids kept).2 j m).trans (fwd k j m)
      · simpa [Std.HashMap.getD_insert,same] using fwd key j m
    · exact ⟨fun m => (List.not_mem_nil m).elim,fun m => (no (empty.mpr m.2)).elim⟩

private theorem drives (h : Table rs g a) (inv : Invariant rs a todo.flatten) :
    Solution rs (trim g a todo) := by
  fun_induction trim g a todo
  · rw [trim]; exact inv.finished
  · rename_i ih; rw [trim]; exact ih h inv
  · rename_i on kept next queue hit ih
    rw [trim,dif_pos on]
    dsimp only
    rw [hit]
    obtain ⟨ids,valid⟩ := step inv h on hit
    exact ih ids valid
  · rename_i off ih; rw [trim,dif_neg off]; exact ih h (inv.skip off)

theorem propagates (h : Built g rs) :
    Solution rs (trim g (Array.replicate rs.size true) g.missing) :=
  drives ⟨h.keys,h.back,fun k j _ => h.forward k j⟩ (initial h)

end ViveProofs.Inputs
