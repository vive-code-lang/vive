-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Fields

/-! Catalog of public numeric schemes and logical frame annotations
    assembled by the package contract query. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (jsonPairs Interface SourceScheme memberName)

abbrev Keys := Option (List String)
abbrev Wanted := String → Bool
abbrev Table := Std.HashMap String Json
abbrev Modules := List Interface

def want (keys : Keys) (n : String) := (keys.map Std.HashSet.ofList).all (·.contains n)

def Selected (keys : Keys) (n : String) := ∀ names, keys = some names → n ∈ names

theorem selected : want keys n ↔ Selected keys n := by cases keys <;> simp [want,Selected]

def decode (logical : Json) : Result Modules := do
  (← jsonPairs logical).mapM fun (_,api) => Interface.fromApi api

def shapes (f : Wanted) (m : Interface) :=
  m.members.toList.filterMap fun (n,mem) =>
    if mem.public && f (m.name ++ "." ++ n) then some (memberName m.package m.name n,mem.api) else none

def schemes (f : Wanted) (m : Interface) :=
  m.schemes.toList.filterMap fun (n,s) =>
    let key := m.name ++ "." ++ n
    if f key then some (key,s) else none

def offers (xs : List (String × SourceScheme)) := xs.map fun (n,s) => (n,Promises.schemeOffer s)

def table (t : Table) (pairs : Wire.Object.Fields) := pairs.foldl (fun s row => s.insert row.1 row.2) t

def inventory (u : Public) (f : Wanted) (modules : Modules) : Promises.Catalog :=
  ⟨table (Promises.headerShapes u) (modules.flatMap (shapes f)),
   Json.mkObj (offers (modules.flatMap (schemes f)))⟩

private theorem append (xs ys : Wire.Object.Fields) :
    Json.mkObj (xs ++ ys) = ys.foldl (fun j row => j.setObjVal! row.1 row.2) (Json.mkObj xs) := by
  induction ys using fromLast with
  | nil => simp
  | append_singleton ys row ih =>
    obtain ⟨k,x⟩ := row
    simp [←List.append_assoc,Wire.Object.last,ih]

private theorem extend (u : Public) (f : Wanted) (xs : Modules) (m : Interface) :
    inventory u f (xs ++ [m]) = (inventory u f xs).extend f m := by
  unfold inventory Promises.Catalog.extend
  simp only [Std.HashMap.fold_eq_foldl_toList,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    table,offers,List.map_append,append,List.foldl_append]
  unfold shapes schemes
  rw [List.foldl_map,List.foldl_filterMap,List.foldl_filterMap]
  congr 1
  · congr 1
    funext acc row
    obtain ⟨n,mem⟩ := row
    dsimp only
    by_cases has : mem.public && f (m.name ++ "." ++ n) <;> simp only [has,Bool.false_eq_true,↓reduceIte]
  · congr 1
    funext acc row
    obtain ⟨n,s⟩ := row
    dsimp only
    by_cases has : f (m.name ++ "." ++ n) <;> simp only [has,Bool.false_eq_true,↓reduceIte]

theorem catalog (u : Public) (logical : Json) (f : Wanted) :
    Promises.catalog u logical f = (decode logical).map (inventory u f) := by
  let read := fun row : String × Json => Interface.fromApi row.2
  let step := fun (c : Promises.Catalog) row => (read row).map (c.extend f)
  have loop (rows : List (String × Json)) (ms : Modules) :
      rows.foldlM step (inventory u f ms) = (rows.mapM read).map (fun next => inventory u f (ms ++ next)) := by
    induction rows generalizing ms with
    | nil => simp [pure,Except.pure,Except.map]
    | cons row rs ih =>
      rw [List.foldlM_cons,List.mapM_cons]
      cases h : read row with
      | error e => simp [step,h,Except.map,bind,Except.bind]
      | ok m =>
        simp only [step,h,Except.map,bind,Except.bind,←extend]
        change rs.foldlM step (inventory u f (ms ++ [m])) = _
        rw [ih]
        cases rs.mapM read <;> simp [List.append_assoc,pure,Except.pure,Except.map]
  unfold Promises.catalog decode
  cases jsonPairs logical with
  | error e => rfl
  | ok rows => exact loop rows []

theorem decoded_module (loaded : decode logical = .ok modules) (mem : m ∈ modules) :
    ∃ key api, (key,api) ∈ Wire.Object.rows logical ∧ Interface.fromApi api = .ok m := by
  obtain ⟨xs,hit,read⟩ := Result.bind_ok loaded
  obtain ⟨_,rfl⟩ := pairs.mp hit
  let decodeOne := fun row : String × Json => Interface.fromApi row.2
  have extract (xs : Wire.Object.Fields) (ms : Modules) (all : xs.mapM decodeOne = .ok ms) (used : m ∈ ms) :
      ∃ pair ∈ xs, decodeOne pair = .ok m := by
    induction xs generalizing ms with
    | nil => cases all; cases used
    | cons row xs ih =>
      rw [List.mapM_cons] at all
      obtain ⟨v,ok,more⟩ := Result.bind_ok all
      obtain ⟨tail,rest,done⟩ := Result.bind_ok more
      cases done
      rcases List.mem_cons.mp used with rfl|h
      · exact ⟨row,by simp,ok⟩
      · obtain ⟨k,m,ok⟩ := ih _ rest h
        exact ⟨k,by simp [m],ok⟩
  obtain ⟨⟨key,api⟩,m,h⟩ := extract _ _ read mem
  exact ⟨key,api,List.mem_reverse.mp m,h⟩

theorem scheme_name (ms : Modules) :
    (key,s) ∈ ms.flatMap (schemes (want keys)) ↔
      ∃ m ∈ ms, ∃ n, m.schemes[n]? = some s ∧ key = m.name ++ "." ++ n ∧ Selected keys key := by
  simp [schemes,List.mem_filterMap,selected,and_assoc]
  constructor
  · rintro ⟨m,hit,n,_,ok,yes,rfl,rfl⟩; exact ⟨m,hit,n,ok,rfl,yes⟩
  · rintro ⟨m,hit,n,ok,rfl,yes⟩; exact ⟨m,hit,n,_,ok,yes,rfl,rfl⟩

end ViveProofs.Packages.Contracts
