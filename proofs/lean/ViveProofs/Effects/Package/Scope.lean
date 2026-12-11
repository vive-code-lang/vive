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

/-- The origin index lets a fresh provider skip the duplicate scan
    without changing the list or its order. -/
theorem Coherent.choices (h : Coherent s) (name origin : String) (qualified : Bool) :
    s.dependencyChoices name origin qualified =
      let choices := s.names.getD name []
      let prior := (choices.head?.bind (s.modules[·]?)).any (·.qualifiedName == name)
      if prior == qualified then choices.insert origin
      else if qualified then [origin] else choices := by
  unfold Scope.dependencyChoices
  cases keys : s.names.getD name [] with
  | nil => cases qualified <;> rfl
  | cons first rest =>
    by_cases present : s.modules.contains origin = true
    · simp [present]
    have fresh : origin ∉ first :: rest := by
      intro mem
      apply present
      exact HashMap.mem_iff_contains.mp (h.names name origin (keys.symm ▸ mem))
    simp [present,List.insert,fresh]

theorem Coherent.add (h : Coherent s) (m : Interface) (local_ : Bool) : Coherent (s.add m local_) := by
  let ms := s.modules.insert m.origin m
  let full := s.qualify m local_
  have present : m.origin ∈ ms := by simp [ms]
  have old : Covered ms s.names := by
    intro n k mem
    simp [ms,h.names n k mem]
  have covered (name : String) (kind : Bool) :
      ∀ k ∈ (if local_ then [m.origin] else s.dependencyChoices name m.origin kind), k ∈ ms := by
    rw [h.choices]
    dsimp only
    split
    · simp [present]
    split
    · unfold List.insert
      split
      · exact old name
      · exact List.forall_mem_cons.mpr ⟨present,old name⟩
    split
    · simp [present]
    · exact old name
  have new_ : Covered ms full := by
    unfold full Scope.qualify
    dsimp only
    split
    · exact old
    · exact old.put _ _ (covered _ _)
  constructor
  · intro k mod hit
    change ms[k]? = some mod at hit
    simp only [ms,HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases Option.some.inj hit
      exact (beq_iff_eq.mp eq).symm
    · exact h.origin _ _ hit
  exact new_.put _ _ (covered _ _)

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

private theorem longer (m : Interface) : m.qualifiedName ≠ m.name := by
  intro eq
  have size := congrArg String.length eq
  simp [Interface.qualifiedName,show ".".length = 1 from rfl] at size

private def Fresh (s : Scope) (name : String) :=
  ∀ (k : String) (m : Interface), s.modules[k]? = some m → m.qualifiedName ≠ name

private theorem Fresh.add (free : Fresh s name) (other : u.qualifiedName ≠ name) :
    Fresh (s.add u false) name := by
  intro k m hit
  change (s.modules.insert u.origin u)[k]? = some m at hit
  rw [HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit; exact other
  · exact free k m hit

private theorem Fresh.install (free : Fresh s m.qualifiedName) : Locates (s.add m false) m.qualifiedName m := by
  have unseen (k : String) : s.modules[k]?.any (·.qualifiedName == m.qualifiedName) = false := by
    cases hit : s.modules[k]? with
    | none => simp
    | some u => simp [free k u hit]
  refine ⟨?_, known_add s m false⟩
  cases keys : s.names.getD m.qualifiedName [] <;>
    simp [Scope.add,Scope.qualify,HashMap.getD_insert,(longer m).symm,Scope.dependencyChoices,keys,unseen]

theorem Locates.keep_dependency (hit : Locates s m.qualifiedName m)
    (owner : u.origin ≠ m.origin) (path : u.qualifiedName ≠ m.qualifiedName) :
    Locates (s.add u false) m.qualifiedName m := by
  refine ⟨?_, hit.2.retain owner⟩
  have known : s.modules[m.origin]? = some m := hit.2
  by_cases same : u.name = m.qualifiedName <;>
    simp [Scope.add,Scope.qualify,HashMap.getD_insert,same,path,Scope.dependencyChoices,hit.1,known]

/-- A unique dependency qualifier remains available in any insertion
    order, including when another supplier has that short name. -/
theorem dependency_module (ms : List Interface) (here : m ∈ ms)
    (origins : (ms.map Interface.origin).Nodup) (paths : (ms.map Interface.qualifiedName).Nodup) :
    (ms.foldl (fun s u => s.add u false) ({} : Scope)).module? m.qualifiedName = .ok m := by
  apply (module_iff (Coherent.empty.group ..)).mpr
  have keep (xs : List Interface) (t : Scope) (known : Locates t m.qualifiedName m)
      (owner : m.origin ∉ xs.map Interface.origin) (path : m.qualifiedName ∉ xs.map Interface.qualifiedName) :
      Locates (xs.foldl (fun s u => s.add u false) t) m.qualifiedName m := by
    induction xs generalizing t with
    | nil => exact known
    | cons u xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at owner path
      exact ih _ (known.keep_dependency (Ne.symm owner.1) (Ne.symm path.1)) owner.2 path.2
  have fresh : Fresh {} m.qualifiedName := by simp [Fresh]
  generalize ({} : Scope) = s at fresh ⊢
  induction ms generalizing s with
  | nil => cases here
  | cons u ms ih =>
    obtain ⟨origin,origins⟩ := List.nodup_cons.mp origins
    obtain ⟨path,paths⟩ := List.nodup_cons.mp paths
    rcases List.mem_cons.mp here with rfl | tail
    · exact keep ms _ fresh.install origin path
    · exact ih tail origins paths _ (fresh.add (fun eq => path (List.mem_map.mpr ⟨_,tail,eq.symm⟩)))

theorem Locates.collision (hit : Locates s m.qualifiedName m)
    (distinct : u.origin ≠ m.origin) (same : u.qualifiedName = m.qualifiedName) :
    ((s.add u false).module? m.qualifiedName).toOption = none := by
  have different : u.name ≠ m.qualifiedName := same ▸ (longer u).symm
  have known : s.modules[m.origin]? = some m := hit.2
  have tie : (s.add u false).names.getD m.qualifiedName [] = [u.origin,m.origin] := by
    simp [Scope.add,Scope.qualify,HashMap.getD_insert,different,same,Scope.dependencyChoices,hit.1,known,List.insert,distinct]
  rw [Scope.module?,tie]
  rfl

abbrev key (m : Interface) (name : String) := memberName m.package m.name name

theorem same (left : Known s m) (right : Known s r) (eq : key m name = key r next) : m = r ∧ name = next := by
  obtain ⟨pkg,mod,n⟩ := member_name_iff.mp eq
  have origin : m.origin = r.origin := by simp [Interface.origin,pkg,mod]
  unfold Known at left right
  rw [origin] at left
  exact ⟨Option.some.inj (left.symm.trans right),n⟩

end ViveProofs.Effects.Package
