-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Catalog

/-! Duplicate public names and missing requested offers refuse the query. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Promises (Published)

variable {u : Public} {report : Json} {keys : Keys} {n : String}

def exposed (keys : Keys) (p : Published) := want keys p.name

def declaration (p : Published) := (p.name,Promises.offer p.worker p.shape)

def offers (keys : Keys) (ms : Public) := (ms.filter (exposed keys)).map declaration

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

private theorem record (xs : Wire.Object.Fields) (m : Published) :
    Promises.add (want keys) (Json.mkObj xs) m =
      if exposed keys m then
        if (xs.map Prod.fst).contains (m.name) then .error s!"ambiguous public procedure {m.name}"
        else .ok (Json.mkObj (xs ++ [declaration m]))
      else .ok (Json.mkObj xs) := by
  unfold Promises.add exposed declaration
  simp only [contains,List.contains_iff_mem,Wire.Object.last]
  cases want keys m.name <;>
    simp [pure,Except.pure,throw,bind,Except.bind]

private theorem collect (before : Wire.Object.Fields) (ms : Public) :
    ms.foldlM (Promises.add (want keys)) (Json.mkObj before) = .ok report ↔
      Fresh before (offers keys ms) ∧ report = Json.mkObj (before ++ offers keys ms) := by
  induction ms generalizing before with
  | nil => simp [offers,Fresh,pure,Except.pure,eq_comm]
  | cons m ms ih =>
    rw [List.foldlM_cons,record]
    by_cases active : exposed keys m
    · have rows : offers keys (m :: ms) = declaration m :: offers keys ms := by simp [offers,active]
      rw [rows,fresh]
      change _ ↔ ((m.name ∉ before.map Prod.fst ∧ _) ∧ _)
      by_cases clash : m.name ∈ before.map Prod.fst
      · simp only [active,List.contains_iff_mem,clash,↓reduceIte,not_true_eq_false,false_and,bind,Except.bind]
        simp
      · simp only [active,List.contains_iff_mem,clash,↓reduceIte,not_false_eq_true,true_and,bind,Except.bind]
        rw [ih]
        simp
    · have rows : offers keys (m :: ms) = offers keys ms := by simp [offers,active]
      rw [rows]
      simpa [active,bind,Except.bind] using ih before

private theorem requested (before : Wire.Object.Fields) (keys : Keys) :
    ((keys.getD []).forM fun n =>
      if ((Json.mkObj before).getObjVal? n).isOk then pure () else (throw s!"no public contract for {n}" : Result _root_.Unit)) =
        .ok () ↔ keys.getD [] ⊆ before.map Prod.fst := by
  rw [Result.forM_ok_iff]
  simp [pure,Except.pure,throw,contains,List.subset_def]

structure Report (u : Public) (keys : Keys) (report : Json) : Prop where
  unique : ((offers keys u).map Prod.fst).Nodup
  needed : keys.getD [] ⊆ (offers keys u).map Prod.fst
  data : report = Json.mkObj (offers keys u)

theorem describe : Promises.describe u keys = .ok report ↔ Report u keys report := by
  let finish := fun (j : Json) => (keys.getD []).forM fun n =>
    if (j.getObjVal? n).isOk then pure () else (throw s!"no public contract for {n}" : Result _root_.Unit)
  change (u.foldlM (Promises.add (want keys)) (Json.mkObj []) >>= fun v => finish v >>= fun _ => pure v) = .ok report ↔ _
  constructor
  · intro done
    obtain ⟨j,valid,more⟩ := Result.bind_ok done
    obtain ⟨free,rfl⟩ := (collect _ _).mp valid
    obtain ⟨_,check,done⟩ := Result.bind_ok more
    exact ⟨free.1,(requested _ _).mp check,(Except.ok.inj done).symm⟩
  · rintro ⟨unique,needed,rfl⟩
    let obj := Json.mkObj (offers keys u)
    have made : u.foldlM (Promises.add (want keys)) (Json.mkObj []) = .ok obj :=
      (collect _ _).mpr ⟨⟨unique,by simp⟩,rfl⟩
    have last : finish obj = .ok () := (requested _ _).mpr needed
    rw [made]
    change (finish obj >>= fun _ => pure obj) = _
    rw [last]; rfl

end ViveProofs.Packages.Contracts
