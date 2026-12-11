-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Root

/-! One ordered root per row of the intermediate source. Its
    mask uses one-based physical indices. The only invocation
    text present among the final leaves comes from masked rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)

namespace Fragment

inductive Series (path : String) (fs : Context) (mask : Nat → Prop) :
    Nat → List ExpandedRow → List Tree → Prop
  | nil : Series path fs mask n [] []
  | next (root : Root path fs n (mask n) r t) (more : Series path fs mask (n+1) rs ts) :
      Series path fs mask n (r::rs) (t::ts)

inductive Failure (path : String) (fs : Context) (mask : Nat → Prop) :
    Nat → List ExpandedRow → String → Prop
  | first (issue : Problem path fs n (mask n) r msg) : Failure path fs mask n (r::rs) msg
  | later (root : Root path fs n (mask n) r t) (bad : Failure path fs mask (n+1) rs msg) :
      Failure path fs mask n (r::rs) msg

theorem seriesOutcome (path : String) (fs : Context) (mask : Nat → Prop)
    (n : Nat) (rs : List ExpandedRow) :
    (∃ ts, Series path fs mask n rs ts) ∨ ∃ msg, Failure path fs mask n rs msg := by
  induction rs generalizing n with
  | nil => exact .inl ⟨[],.nil⟩
  | cons r rs rest =>
    rcases rootOutcome path fs n (mask n) r with ⟨_,head⟩ | ⟨msg,bad⟩
    · rcases rest (n+1) with ⟨_,tail⟩ | ⟨msg,bad⟩
      · exact .inl ⟨_,.next head tail⟩
      · exact .inr ⟨msg,.later head bad⟩
    · exact .inr ⟨msg,.first bad⟩

theorem Series.rows (h : Series path fs mask n rs ts) : ts.map Tree.row = rs := by
  induction h with
  | nil => rfl
  | next root _ ih => rw [List.map_cons,root.row,ih]

theorem Series.unique (h : Series path fs mask n rs ts) (k : Series path fs mask n rs us) : ts = us := by
  induction h generalizing us with
  | nil => cases k; rfl
  | next a _ ih => cases k with | next b tail => rw [a.unique b,ih tail]

theorem Series.at_ {i : Nat} (h : Series path fs mask n rs ts) (r : rs[i]? = some x) :
    ∃ t, ts[i]? = some t ∧ Root path fs (n+i) (mask (n+i)) x t := by
  induction h generalizing i with
  | nil => simp at r
  | next a _ ih =>
    cases i with
    | zero => cases r; exact ⟨_,rfl,a⟩
    | succ i => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (i:=i) r

theorem Series.root {i : Nat} (h : Series path fs mask n rs ts) (at_ : ts[i]? = some t) :
    rs[i]? = some t.row ∧ Root path fs (n+i) (mask (n+i)) t.row t := by
  have r : rs[i]? = some t.row := by rw [←h.rows,List.getElem?_map,at_]; rfl
  obtain ⟨_,hit,yes⟩ := h.at_ r
  rw [Option.some.inj (hit.symm.trans at_)] at yes
  exact ⟨r,yes⟩

def Triggered (fs : Context) (mask : Nat → Prop) (n : Nat) (rs : List ExpandedRow) :=
  ∃ (i : Nat) (r : ExpandedRow), rs[i]? = some r ∧ Trigger fs (n+i) (mask (n+i)) r

theorem Series.changed (h : Series path fs mask n rs ts) : ts.any Tree.changed ↔ Triggered fs mask n rs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,mem,yes⟩
    obtain ⟨i,obs⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨site,origin⟩ := h.root obs
    exact ⟨i,t.row,site,origin.changed.mp yes⟩
  · rintro ⟨i,r,obs,yes⟩
    obtain ⟨t,hit,origin⟩ := h.at_ obs
    exact ⟨t,List.mem_of_getElem? hit,origin.changed.mpr yes⟩

private theorem Root.remaining (h : Root path fs n mask r t) (found : c ∈ leaves [t]) (invoke : Invokes c) :
    mask ∧ c = r := by
  by_cases hidden_ : mask
  · rw [h.hidden hidden_] at found
    exact ⟨hidden_,by simpa [leaves] using found⟩
  · exact ((h.visible hidden_).final c found invoke).elim

theorem Series.remaining (h : Series path fs mask n rs ts) (mem : r ∈ leaves ts) (invoke : Invokes r) :
    ∃ i, mask (n+i) ∧ rs[i]? = some r := by
  induction h with
  | nil => simp [leaves] at mem
  | @next n x tree xs trees root _ ih =>
    change r ∈ leaves ([tree] ++ trees) at mem
    rw [leaves_append,List.mem_append] at mem
    rcases mem with first|later
    · obtain ⟨yes,rfl⟩ := root.remaining first invoke
      exact ⟨0,yes,rfl⟩
    · obtain ⟨i,yes,at_⟩ := ih later
      exact ⟨i+1,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using yes,at_⟩

end Fragment

end ViveProofs.Parser.Family
