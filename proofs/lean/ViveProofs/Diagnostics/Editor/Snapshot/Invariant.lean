-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Execution
import Vive.Source.Module

/-! Each context of raw source capture keeps a unique input text per canonical path. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

abbrev Table := Std.HashMap String String

def provided (tab : Table) (key value : String) := ∀ t, tab[key]? = some t → value = t

def consistent (tab : Table) (files : Texts) := ∀ pair ∈ files, provided tab pair.1 pair.2

def has (files : Texts) (key : String) := key ∈ files.map Prod.fst

theorem has_iff : has files path ↔ ∃ text, (path,text) ∈ files := by
  simp [has,List.mem_map]

structure Recorded (tab : Table) (s : Snapshot) : Prop where
  text : consistent tab s.texts
  index : ∀ path, path ∈ s.seen ↔ has s.texts path
  distinct : (s.texts.map Prod.fst).Nodup

theorem Recorded.empty {s : Snapshot} (seen : s.seen = ∅) (keys : s.texts = []) : Recorded tab s :=
  ⟨by simp [keys,consistent],by simp [seen,keys,has],by simp [keys]⟩

def Same (x y : Snapshot) := y.seen = x.seen ∧ y.texts = x.texts

theorem Recorded.copy (h : Recorded tab x) (same : Same x y) : Recorded tab y :=
  ⟨by rw [same.2];exact h.text,by rw [same.1,same.2];exact h.index,by rw [same.2];exact h.distinct⟩

def add (s : Snapshot) (path text : String) : Snapshot := {s with seen := s.seen.insert path, texts := (path,text) :: s.texts}

theorem Recorded.new {text : String} (h : Recorded tab s) (unseen : ¬s.seen.contains key) (value : provided tab key text) :
    Recorded tab (add s key text) := by
  refine ⟨List.forall_mem_cons.mpr ⟨value,h.text⟩,?_,?_⟩
  · intro path
    change path ∈ s.seen.insert key ↔ path ∈ key :: s.texts.map Prod.fst
    rw [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,h.index path]
    exact or_congr eq_comm Iff.rfl
  · exact List.nodup_cons.mpr ⟨fun bad => unseen ((h.index _).mpr bad),h.distinct⟩

def Extends (x y : Snapshot) := ∃ fresh, y.texts = fresh ++ x.texts

theorem Extends.same {x y : Snapshot} (h : y.texts = x.texts) : Extends x y := ⟨[],h⟩

theorem Extends.trans (h : Extends x y) (next : Extends y z) : Extends x z := by
  obtain ⟨xs,a⟩ := h
  obtain ⟨ys,b⟩ := next
  exact ⟨ys ++ xs,by rw [b,a,List.append_assoc]⟩

theorem Extends.keep (h : Extends x y) (old : has x.texts path) : has y.texts path := by
  obtain ⟨more,eq⟩ := h
  simp [has,eq] at *
  exact .inr old

theorem supplied {path : System.FilePath} {tab : Table} (hit : tab[path.toString]? = some text) :
    Snapshot.fetch path tab at_ = pure text := by simp [Snapshot.fetch,hit]

theorem loaded (returned : Returned (Snapshot.fetch path tab at_) s text t) : provided tab path.toString text := by
  intro expected hit
  rw [supplied hit,given] at returned
  exact returned.1.symm

theorem resolved (run : Returned (Snapshot.resolve base choices req site) u (next,selected) v) : Same base next := by
  obtain ⟨physical,_,_,run⟩ := then_.mp run
  simp only [proceed] at run
  split at run <;> obtain ⟨eq,_⟩ := given.mp run <;> cases (Prod.mk.inj eq).1 <;> exact ⟨rfl,rfl⟩

theorem parsed (run : Returned (Snapshot.parseImports path base text tab) s (out,imported) t) : Same base out := by
  unfold Snapshot.parseImports at run
  repeat' first
    | (obtain ⟨eq,_⟩ := given.mp run
       cases (Prod.mk.inj eq).1
       exact ⟨rfl,rfl⟩)
    | obtain ⟨_,_,_,run⟩ := then_.mp run
    | simp only [proceed] at run
    | split at run

end Capture

end ViveProofs.Diagnostics.Editor
