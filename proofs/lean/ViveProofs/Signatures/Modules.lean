-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature
import Vive.Core.Result

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- Each input map entry is decoded before projection. Its key identifies
    the package and module recovered by the decoder. -/
structure Read (pair : String × Json) (m : Interface) : Prop where
  api : Interface.fromApi pair.2 = .ok m
  key : pair.1 = m.origin

private theorem read_iff : signatureModule row = .ok m ↔ Read row m := by
  constructor
  · intro h
    obtain ⟨n,checked,ok⟩ := Vive.Core.Result.bind_ok h
    simp only [beq_iff_eq] at ok
    split at ok
    · cases ok; exact ⟨checked,by assumption⟩
    · contradiction
  · rintro ⟨checked,key⟩
    simp [signatureModule, checked, key, bind, Except.bind]
    rfl

inductive Loaded : List (String × Json) → List Interface → Prop where
  | nil : Loaded [] []
  | cons : Read row m → Loaded rest tail → Loaded (row::rest) (m::tail)

theorem Loaded.member (h : Loaded pairs modules) (inPairs : p ∈ pairs) :
    ∃ m ∈ modules, Read p m := by
  induction h with
  | nil => contradiction
  | cons hr tail ih =>
    rcases List.mem_cons.mp inPairs with rfl | pt
    · exact ⟨_,List.mem_cons_self,hr⟩
    · obtain ⟨m,hm,ok⟩ := ih pt
      exact ⟨m,List.mem_cons_of_mem _ hm,ok⟩

theorem Loaded.origin (h : Loaded pairs modules) (inModules : m ∈ modules) :
    ∃ api, (m.origin,api) ∈ pairs ∧ Interface.fromApi api = .ok m := by
  induction h with
  | nil => contradiction
  | @cons row _ _ _ hr tail ih =>
    rcases List.mem_cons.mp inModules with rfl | pt
    · exact ⟨row.2, by simp [← hr.key], hr.api⟩
    · obtain ⟨api,hm,ok⟩ := ih pt
      exact ⟨api,List.mem_cons_of_mem _ hm,ok⟩

private theorem map_iff (pairs : List (String × Json)) :
    pairs.mapM signatureModule = .ok ms ↔ Loaded pairs ms := by
  induction pairs generalizing ms with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons row rs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨m,hr,h⟩ := Vive.Core.Result.bind_ok h
      obtain ⟨tail,rest,eq⟩ := Vive.Core.Result.bind_ok h
      cases eq
      exact .cons (read_iff.mp hr) (ih.mp rest)
    · intro h
      cases h with
      | cons one many => rw [read_iff.mpr one, ih.mpr many]; rfl

def Snapshot (logical : Json) (ms : List Interface) : Prop :=
  ∃ pairs, jsonPairs logical = .ok pairs ∧ Loaded pairs ms

theorem modules_iff : signatureModules logical = .ok ms ↔ Snapshot logical ms := by
  change ((jsonPairs logical) >>= fun pairs => pairs.mapM signatureModule) = .ok ms ↔ _
  constructor
  · intro h
    obtain ⟨pairs,hp,ok⟩ := Vive.Core.Result.bind_ok h
    exact ⟨pairs,hp,(map_iff _).mp ok⟩
  · rintro ⟨pairs,hp,ok⟩
    rw [hp]
    exact (map_iff _).mpr ok

theorem Snapshot.read (h : Snapshot logical ms) (pairs : jsonPairs logical = .ok entries)
    (row : (key,api) ∈ entries) :
    ∃ m ∈ ms, Interface.fromApi api = .ok m ∧ m.origin = key := by
  obtain ⟨_,hr,ok⟩ := h
  rw [pairs] at hr
  cases hr
  obtain ⟨m,hm,checked⟩ := ok.member row
  exact ⟨m,hm,checked.api,checked.key.symm⟩

/-- A bad logical module anywhere in the request invalidates every selection,
    including requests for a different module or package. -/
theorem malformed (pairs : jsonPairs logical = .ok entries) (row : (key,api) ∈ entries)
    (bad : ¬ ∃ m, Interface.fromApi api = .ok m ∧ m.origin = key) (identity : String) (entry : Option String) :
    ∃ e, callableSignatures identity logical entry = .error e := by
  cases h : callableSignatures identity logical entry with
  | error e => exact ⟨e,rfl⟩
  | ok j =>
    obtain ⟨ms,hms,_⟩ := Vive.Core.Result.bind_ok h
    obtain ⟨m,_,ok⟩ := (modules_iff.mp hms).read pairs row
    exact (bad ⟨m,ok⟩).elim

end ViveProofs.Signatures
