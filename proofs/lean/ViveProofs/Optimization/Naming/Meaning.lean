-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Arrival

/-! An SSA key denotes a ground definition or the possible definitions reaching a join slot. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Meaning {cfg : CFG} (path : Routes cfg) : Value → Value → Prop
  | .param pc i => At path pc i
  | key => (key = ·)

theorem meaning_ground {path : Routes cfg} (base : Ground key) : Meaning path key = (key = ·) := by
  cases key <;> first | rfl | contradiction

theorem Witness.meaning (h : Witness path v n key) (ground : Ground v) : Meaning path key v := by
  rcases h with eq | ⟨m,_,_,_,rfl,at_⟩
  · rw [eq,meaning_ground ground]
  exact ⟨m,at_⟩

structure Matches {cfg : CFG} (path : Routes cfg) (v : Value) (n : Nat) (key : Value) (here : Value → Prop) : Prop where
  reached : Witness path v n key
  reflects : Relay (Meaning path key) here

theorem Matches.same (ground : Ground v) (value : site v) (eq : key = v) : Matches path v n key site := by
  refine ⟨.inl eq,?_⟩
  rw [eq,meaning_ground ground]
  exact fun _ h => h ▸ value

theorem Matches.next (m : Matches path v n key old) (le : n ≤ k) (extend_ : Relay old new_) : Matches path v k key new_ :=
  ⟨m.reached.more le,m.reflects.trans extend_⟩

theorem found (h : (e : SiteEffects).definition side i = some v) : (i,v) ∈ changes e side := by
  rw [definition] at h
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right a List.mem_cons_self

theorem skipped (h : (e : SiteEffects).definition side i = none) : Keeps i (changes e side) := by
  rw [definition] at h
  intro v mem
  have := List.lookup_eq_none_iff.mp h _ mem
  simp at this

def Described {cfg : CFG} (path : Routes cfg) (n : Nat) :=
  ∀ {pc i v key}, Ground v → Arrived path v n pc i → Named cfg pc i key → Matches path v n key (At path pc i)

theorem Described.incoming {path : Routes cfg} (here : Described path n) (base : Ground v)
    (sent : Delivered path v n e i) (named : Incoming cfg e i key) : Matches path v n key (On path e i) := by
  have start : On path e i v := ⟨_,sent⟩
  cases named with
  | entry =>
    cases sent with | entry same => exact .same base start same
  | write hit => exact .same base start (sent.output (found hit))
  | copied hit key =>
    obtain ⟨src,back⟩ := sent.source (found hit)
    exact (here base src key).next (by omega) back
  | kept hit key =>
    have none_ := skipped hit
    exact (here base (sent.inherit none_) key).next (by omega) (.keep none_)

theorem common {self : Value} {norm : α → Value} {vs : List α}
    (hit : self.commonBy? norm vs = some v) (raw : x ∈ vs) :
    norm x = self ∨ norm x = v := by
  induction vs with
  | nil => contradiction
  | cons h tail ih =>
    rw [Value.commonBy?] at hit
    split at hit
    · rename_i same
      rcases List.mem_cons.mp raw with rfl | mem
      · exact .inl (eq_of_beq same)
      exact ih hit mem
    split at hit <;> try contradiction
    rename_i all
    cases Option.some.inj hit
    rcases List.mem_cons.mp raw with rfl | mem
    · exact .inr rfl
    simpa using List.all_eq_true.mp all _ mem

theorem row_for {edges : List Edge} (order : (rows : List (Edge × Value)).map Prod.fst = edges.reverse) (mem : e ∈ edges) :
    ∃ v, (e,v) ∈ rows := by
  have hit : e ∈ rows.map Prod.fst := order.symm ▸ List.mem_reverse.mpr mem
  obtain ⟨⟨_,v⟩,found,rfl⟩ := List.mem_map.mp hit
  exact ⟨v,found⟩

end ViveProofs.Optimization.Naming
