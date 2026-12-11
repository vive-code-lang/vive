-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Catalog

/-! The public contract report contains precisely the requested numeric
    schemes and nonprivate members. An ambiguous member name refuses
    the query, as does a requested name with no published definition. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Wire.Object (Fields)
open Vive.Surface.Package (SourceScheme)

variable {u : Public} {logical report : Json} {keys : Keys} {modules : Modules} {n : String}

def nameOf (m : Member) := Promises.publicName m.signature

def exposed (keys : Keys) (m : Member) := !m.signature.isPrivate && want keys (nameOf m)

def declaration (c : Promises.Catalog) (m : Member) := (nameOf m,Promises.offer m c.shapes[m.signature.name]?)

def physical (c : Promises.Catalog) (keys : Keys) (ms : List Member) :=
  (ms.filter (exposed keys)).map (declaration c)

def Fresh (before new : Wire.Object.Fields) := (new.map Prod.fst).Nodup ∧
  ∀ n ∈ new.map Prod.fst, n ∉ before.map Prod.fst

private theorem fresh (xs ys : Wire.Object.Fields) (row : String × Json) :
    Fresh xs (row::ys) ↔ row.1 ∉ xs.map Prod.fst ∧ Fresh (xs ++ [row]) ys := by
  simp only [Fresh,List.map_cons,List.map_append,List.map_nil,List.nodup_cons,List.forall_mem_cons,List.mem_append,
    List.mem_singleton,not_or]
  constructor
  · rintro ⟨⟨not_,keys⟩,absent,disjoint⟩
    exact ⟨absent,keys,fun n m => ⟨disjoint n m,fun h => not_ (h ▸ m)⟩⟩
  · rintro ⟨absent,keys,disjoint⟩
    exact ⟨⟨fun m => (disjoint _ m).2 rfl,keys⟩,absent,fun n m => (disjoint n m).1⟩

private theorem isOk (r : Result α) : r.isOk ↔ ∃ v, r = .ok v := by cases r <;> simp [Except.isOk,Except.toBool]

theorem contains (xs : Wire.Object.Fields) (n : String) :
    ((Json.mkObj xs).getObjVal? n).isOk ↔ n ∈ xs.map Prod.fst := by
  simp [isOk,Wire.Object.lookup,←Option.isSome_iff_exists,List.lookup_isSome_iff]

private theorem record (c : Promises.Catalog) (xs : Wire.Object.Fields) (m : Member) :
    c.add (want keys) (Json.mkObj xs) m =
      if exposed keys m then
        if (xs.map Prod.fst).contains (nameOf m) then .error s!"ambiguous public procedure {nameOf m}"
        else .ok (Json.mkObj (xs ++ [declaration c m]))
      else .ok (Json.mkObj xs) := by
  unfold Promises.Catalog.add exposed declaration nameOf
  dsimp only
  simp only [contains,List.contains_iff_mem,Wire.Object.last]
  cases m.signature.isPrivate <;> cases want keys (Promises.publicName m.signature) <;>
    simp [pure,Except.pure,throw,bind,Except.bind]

private theorem collect (c : Promises.Catalog) (before : Wire.Object.Fields) (ms : List Member) :
    ms.foldlM (c.add (want keys)) (Json.mkObj before) = .ok report ↔
      Fresh before (physical c keys ms) ∧ report = Json.mkObj (before ++ physical c keys ms) := by
  induction ms generalizing before with
  | nil => simp [physical,Fresh,pure,Except.pure,eq_comm]
  | cons m ms ih =>
    rw [List.foldlM_cons,record]
    by_cases active : exposed keys m
    · have rows : physical c keys (m :: ms) = declaration c m :: physical c keys ms := by simp [physical,active]
      rw [rows,fresh]
      change _ ↔ ((nameOf m ∉ before.map Prod.fst ∧ _) ∧ _)
      by_cases clash : nameOf m ∈ before.map Prod.fst
      · simp only [active,List.contains_iff_mem,clash,↓reduceIte,not_true_eq_false,false_and,bind,Except.bind]
        simp
      · simp only [active,List.contains_iff_mem,clash,↓reduceIte,not_false_eq_true,true_and,bind,Except.bind]
        rw [ih]
        simp
    · have rows : physical c keys (m :: ms) = physical c keys ms := by simp [physical,active]
      rw [rows]
      simpa [active,bind,Except.bind] using ih before

private theorem requested (before : Wire.Object.Fields) (keys : Keys) :
    ((keys.getD []).forM fun n =>
      if ((Json.mkObj before).getObjVal? n).isOk then pure () else (throw s!"no public procedure {n}" : Result _root_.Unit)) =
        .ok () ↔ keys.getD [] ⊆ before.map Prod.fst := by
  rw [Result.forM_ok_iff]
  simp [pure,Except.pure,throw,contains,List.subset_def]

def sources (keys : Keys) (ms : Modules) := offers (ms.flatMap (schemes (want keys)))

def declarations (u : Public) (keys : Keys) (ms : Modules) := physical (inventory u (want keys) ms) keys u.members

def offeredFields (u : Public) (keys : Keys) (ms : Modules) := sources keys ms ++ declarations u keys ms

structure Report (u : Public) (logical : Json) (keys : Keys) (modules : Modules) (report : Json) : Prop where
  loaded : decode logical = .ok modules
  fresh : Fresh (sources keys modules) (declarations u keys modules)
  needed : keys.getD [] ⊆ (offeredFields u keys modules).map Prod.fst
  data : report = Json.mkObj (offeredFields u keys modules)

theorem describe : Promises.describe u logical keys = .ok report ↔ ∃ modules, Report u logical keys modules report := by
  let finish := fun (j : Json) => (keys.getD []).forM fun n =>
    if (j.getObjVal? n).isOk then pure () else (throw s!"no public procedure {n}" : Result _root_.Unit)
  change (Promises.catalog u logical (want keys) >>= fun c =>
    u.members.foldlM (c.add (want keys)) c.schemes >>= fun v => finish v >>= fun _ => pure v) = .ok report ↔ _
  rw [catalog]
  constructor
  · intro ok
    cases hit : decode logical with
    | error e => simp [hit,Except.map,bind,Except.bind] at ok
    | ok modules =>
      rw [hit] at ok
      let c := inventory u (want keys) modules
      change (u.members.foldlM (c.add (want keys)) (Json.mkObj (sources keys modules)) >>= fun v => finish v >>= fun _ => pure v) = _ at ok
      obtain ⟨j,valid,more⟩ := Result.bind_ok ok
      obtain ⟨free,rfl⟩ := (collect _ _ _).mp valid
      obtain ⟨_,check,done⟩ := Result.bind_ok more
      exact ⟨modules,hit,free,(requested _ _).mp check,(Except.ok.inj done).symm⟩
  · rintro ⟨ms,hit,free,needed,rfl⟩
    let c := inventory u (want keys) ms
    let obj := Json.mkObj (offeredFields u keys ms)
    have mid : u.members.foldlM (c.add (want keys)) c.schemes = .ok obj := (collect c _ _).mpr ⟨free,rfl⟩
    have last : finish obj = .ok () := (requested _ _).mpr needed
    rw [hit]
    change (u.members.foldlM (c.add (want keys)) c.schemes >>= fun v => finish v >>= fun _ => pure v) = _
    rw [mid]
    change (finish obj >>= fun _ => pure obj) = _
    rw [last]; rfl

end ViveProofs.Packages.Contracts
