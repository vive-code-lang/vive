-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Values

/-! An inline array cell in the source and its replacement scalar in
    the target hold the same value. A cell loan transfers that equality
    to the borrowed reference until the projection reads it. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference Correspondence.Frame

structure Binding where
  root : Nat
  index : Option Nat
  home : Nat
  deriving DecidableEq

abbrev Bindings := List Binding

def Binding.read (b : Binding) (s : Slots) (v : Value) : Prop :=
  match b.index with
  | none => liveAt s b.root = .ok (.reference v)
  | some i => ∃ xs, liveAt s b.root = .ok (.record xs) ∧ xs[i]? = some v

def Binding.holds (b : Binding) (s t : Slots) :=
  ∃ v, b.read s v ∧ liveAt t b.home = .ok v

def Held (bs : Bindings) (s t : Slots) := ∀ b ∈ bs, b.holds s t

def home? (bs : Bindings) (root : Nat) (index : Option Nat) :=
  (bs.find? fun b => b.root == root && b.index == index).map Binding.home

theorem Held.found (held : Held bs s t) (hit : home? bs root index = some home) :
    Binding.holds ⟨root,index,home⟩ s t := by
  obtain ⟨b,ok,rfl⟩ := Option.map_eq_some.mp hit
  have match_ := List.find?_some ok
  simp only [Bool.and_eq_true,beq_iff_eq] at match_
  rw [←match_.1,←match_.2]
  exact held _ (List.mem_of_find?_eq_some ok)

private def stable (ins : Instr) (i : Nat) := match ins with
  | .step op .. => Homes.stable op i
  | _ => true

private theorem stable_read (step : perform ins policy s mem = .ok out) (safe : stable ins i) :
    liveAt out.slots i = liveAt s i := by
  cases ins with
  | ret _ | fault => contradiction
  | jump _ => cases step; rfl
  | step op y n =>
    cases raw : runOp policy s mem op <;> simp only [perform,raw,Except.map] at step <;> cases step
    simp only [liveAt,Homes.sameSlot raw safe]

def retained (bs : Bindings) (i j : Instr) :=
  bs.filter fun b => stable i b.root && stable j b.home

theorem Held.retained (known : Held bs s t)
    (left : perform i policy s mem = .ok x) (right : perform j policy t mem = .ok y) :
    Held (retained bs i j) x.slots y.slots := by
  intro b hit
  obtain ⟨mem,both⟩ := List.mem_filter.mp hit
  obtain ⟨src,dst⟩ := Bool.and_eq_true_iff.mp both
  simpa only [Binding.holds,Binding.read,stable_read left src,stable_read right dst] using known b mem

/-- An exchange only changes its input slot and one cell of the array. -/
def untouched (bs : Bindings) (root index item : Nat) :=
  bs.filter fun b => b.root != item && (b.root != root || b.index != some index)

theorem Held.untouched (known : Held bs s t) (arr : liveAt s root = .ok (.record xs)) :
    Held (untouched bs root index item)
      ((s.set! root (some (.record (xs.set index v)))).set! item (some old)) t := by
  have live := Ownership.inFrame (liveAt_iff.mp arr)
  intro b prior
  obtain ⟨mem,keep⟩ := List.mem_filter.mp prior
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at keep
  obtain ⟨w,read,here⟩ := known _ mem
  refine ⟨w,?_,here⟩
  unfold Binding.read at read ⊢
  rw [liveAt_set_other keep.1.symm]
  by_cases same : b.root = root
  · have other := keep.2.resolve_left (fun diff => diff same)
    rw [same,arr] at read
    rw [same,liveAt_set_self live]
    cases k : b.index <;> rw [k] at read other
    · cases read
    · obtain ⟨_,eq,atValue⟩ := read
      cases eq
      exact ⟨_,rfl,(List.getElem?_set_ne (by simpa [ne_comm] using other)).trans atValue⟩
  · rwa [liveAt_set_other (Ne.symm same)]

def saved (bs : Bindings) (root index home : Nat) :=
  ⟨root,some index,home⟩ :: bs.filter (·.home != home)

theorem Held.saved (known : Held bs s t) (value : (Binding.mk root (some i) home).read s v)
    (room : home < t.size) : Held (saved bs root i home) s (t.set! home (some v)) := by
  intro b hit
  rcases List.mem_cons.mp hit with rfl | prior
  · exact ⟨v,value,liveAt_set_self room _⟩
  obtain ⟨mem,keep⟩ := List.mem_filter.mp prior
  obtain ⟨w,read,here⟩ := known _ mem
  exact ⟨w,read,(liveAt_set_other (bne_iff_ne.mp keep).symm).trans here⟩

end Vive.Compiler.Optimization.ScalarArray
