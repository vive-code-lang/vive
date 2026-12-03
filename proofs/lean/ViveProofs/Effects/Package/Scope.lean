-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Names

/-! A scope relates import spellings to module origins. Insertion
    retains all prior origin keys, records the new module, and may
    shadow a short spelling with a local one. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

def Known (s : Scope) (m : Interface) := s.modules[m.origin]? = some m

def Covered (ms : HashMap String Interface) (names : HashMap String (List String)) :=
  ∀ n, ∀ k ∈ names.getD n [], k ∈ ms

structure Coherent (s : Scope) : Prop where
  origin : ∀ (k : String) (m : Interface), s.modules[k]? = some m → k = m.origin
  names : Covered s.modules s.names

theorem Coherent.empty : Coherent {} := ⟨by simp,by simp [Covered]⟩

private theorem Covered.put (h : Covered ms entries) (key : String) (vs : List String) (fresh : ∀ k ∈ vs, k ∈ ms) :
    Covered ms (entries.insert key vs) := by
  intro n k mem
  rw [HashMap.getD_insert] at mem
  split at mem
  · exact fresh _ mem
  · exact h _ _ mem

theorem Coherent.add (h : Coherent s) (m : Interface) (local_ : Bool) : Coherent (s.add m local_) := by
  let ms := s.modules.insert m.origin m
  let full := s.qualify m local_
  have present : m.origin ∈ ms := by simp [ms]
  have old : Covered ms s.names := by
    intro n k mem
    simp [ms,h.names n k mem]
  have new_ : Covered ms full := by
    unfold full Scope.qualify
    dsimp only
    split
    · exact old
    · exact old.put _ _ (by simp [present])
  constructor
  · intro k mod hit
    change ms[k]? = some mod at hit
    simp only [ms,HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases Option.some.inj hit
      exact (beq_iff_eq.mp eq).symm
    · exact h.origin _ _ hit
  apply new_.put
  cases local_
  · exact List.forall_mem_cons.mpr ⟨present,new_ m.name⟩
  · simp [present]

theorem Coherent.group (h : Coherent scope) (ms : List Interface) (local_ : Bool) :
    Coherent (ms.foldl (fun s m => s.add m local_) scope) := by
  induction ms generalizing scope with
  | nil => exact h
  | cons m _ ih => exact ih (h.add m local_)

theorem known_add (s : Scope) (m : Interface) (local_ : Bool) : Known (s.add m local_) m := by
  change (s.modules.insert m.origin m)[m.origin]? = some m
  simp

theorem Known.retain (know : Known s m) (other : m'.origin ≠ m.origin) : Known (s.add m' local_) m := by
  change (s.modules.insert m'.origin m')[m.origin]? = some m
  simpa [HashMap.getElem?_insert,other] using know

theorem known_group (ms : List Interface) (distinct : (ms.map Interface.origin).Nodup) (here : m ∈ ms) :
    Known (ms.foldl (fun s m => s.add m local_) scope) m := by
  have keep (xs : List Interface) (no : m.origin ∉ xs.map Interface.origin) (s : Scope) (have_ : Known s m) :
      Known (xs.foldl (fun s m => s.add m local_) s) m := by
    induction xs generalizing s with
    | nil => exact have_
    | cons x xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at no
      exact ih no.2 _ (have_.retain (Ne.symm no.1))
  induction ms generalizing scope with
  | nil => cases here
  | cons head rest ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp here with rfl|tail
    · exact keep _ no _ (known_add ..)
    · exact ih nd tail

def Locates (s : Scope) (name : String) (m : Interface) := s.names.getD name [] = [m.origin] ∧ Known s m

theorem module_iff (ok : Coherent s) : s.module? n = .ok m ↔ Locates s n m := by
  constructor
  · intro run
    unfold Scope.module? at run
    split at run <;> try contradiction
    rename_i key found
    have has := ok.names n key (by rw [found]; simp)
    have hit : s.modules[key]? = some m := by
      rw [HashMap.getElem?_eq_some_getElem (h' := has)]
      have eq := Except.ok.inj run
      rw [HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,HashMap.getElem?_eq_some_getElem (h' := has)] at eq
      exact congrArg some eq
    cases ok.origin _ _ hit
    exact ⟨found,hit⟩
  · rintro ⟨found,hit⟩
    simp [Scope.module?,found,HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,show s.modules[m.origin]? = some m from hit]
    rfl

abbrev key (m : Interface) (name : String) := memberName m.package m.name name

theorem same (left : Known s m) (right : Known s r) (eq : key m name = key r next) : m = r ∧ name = next := by
  obtain ⟨pkg,mod,n⟩ := member_name_iff.mp eq
  have origin : m.origin = r.origin := by simp [Interface.origin,pkg,mod]
  unfold Known at left right
  rw [origin] at left
  exact ⟨Option.some.inj (left.symm.trans right),n⟩

end ViveProofs.Effects.Package
