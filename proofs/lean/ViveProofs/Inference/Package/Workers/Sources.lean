-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Schemes
import ViveProofs.Surface.Rewrite.Arrays

/-! The compiler imports a logical unit for every external required
    definition, in table traversal order. It registers the canonical
    identity of every public scheme, including local declarations. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (RequiredUnits Interface SourceScheme Scope memberName linked)
open ViveProofs.Surface.Rewrite (bind_ok)

abbrev NameSet := Std.HashSet String
abbrev SourceUnit := String × ParsedModule

structure Entry where
  owner : Interface
  name : String
  payload : SourceScheme

def Entry.key (r : Entry) := memberName r.owner.package r.owner.name r.name
def Entry.path (r : Entry) (occupied : NameSet := {}) := RequiredUnits.path r.owner r.name occupied

def Entry.resolve (scope : Scope) (r : Entry) (occupied : NameSet := {}) := linked scope r.owner (r.path occupied) r.payload.unit

def entries (scope : Scope) : List Entry :=
  scope.modules.toList.flatMap fun (_,m) => m.schemes.toList.map (fun (n,t) => ⟨m,n,t⟩)

theorem entry_iff (scope : Scope) (r : Entry) : r ∈ entries scope ↔
    (∃ key : String, scope.modules[key]? = some r.owner) ∧ r.owner.schemes[r.name]? = some r.payload := by
  obtain ⟨m,n,t⟩ := r
  simp [entries,Std.HashMap.mem_toList_iff_getElem?_eq_some,and_comm,and_left_comm,and_assoc]

def External (locals : NameSet) (r : Entry) := r.owner.origin ∉ locals

def Eligible (scope : Scope) (locals : NameSet) (r : Entry) (occupied : NameSet := {}) :=
  External locals r → ∃ u, r.resolve scope occupied = .ok u

def supplied (scope : Scope) (locals occupied : NameSet) (r : Entry) : Option SourceUnit :=
  if locals.contains r.owner.origin then none else (r.resolve scope occupied).toOption.map (r.path occupied,·)

def installed (rs : List Entry) (initial : NameSet) := rs.foldl (fun out r => out.insert r.key) initial

structure Read (scope : Scope) (locals : NameSet) (rs : List Entry) (initial out : RequiredUnits) (occupied : NameSet := {}) : Prop where
  ready : ∀ r ∈ rs, Eligible scope locals r occupied
  names : out.names = installed rs initial.names
  sources : out.units.toList = initial.units.toList ++ rs.filterMap (supplied scope locals occupied)

theorem supplied_iff (scope : Scope) (locals : NameSet) (r : Entry) (path : String) (u : ParsedModule) :
    supplied scope locals occupied r = some (path,u) ↔ External locals r ∧ r.path occupied = path ∧ r.resolve scope occupied = .ok u := by
  unfold supplied External
  rw [Std.HashSet.mem_iff_contains]
  cases r.resolve scope occupied <;> cases locals.contains r.owner.origin <;> simp [Except.toOption]

private def step (scope : Scope) (locals occupied : NameSet) (q : RequiredUnits) (r : Entry) :=
  RequiredUnits.add scope locals r.owner q r.name r.payload occupied

private theorem flatten {α β γ : Type} {xs : List α} {f : α → List β} {read : γ → β → Except String γ} (q : γ) :
    (xs.flatMap f).foldlM read q = xs.foldlM (fun a b => (f b).foldlM read a) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.foldlM_append,List.foldlM_cons,ih]

private theorem loading (scope : Scope) (locals : NameSet) :
    RequiredUnits.load scope locals occupied = (entries scope).foldlM (step scope locals occupied) {} := by
  simp only [RequiredUnits.load,Std.HashMap.foldM_eq_foldlM_toList,entries,flatten,List.foldlM_map,step]

private theorem step_eq (scope : Scope) (locals : NameSet) (q : RequiredUnits) (r : Entry) :
    step scope locals occupied q r =
      if locals.contains r.owner.origin then .ok {q with names := q.names.insert r.key}
      else (r.resolve scope occupied).map fun u => ⟨q.names.insert r.key,q.units.push (r.path occupied,u)⟩ := by
  unfold step RequiredUnits.add
  split <;> first | rfl | (dsimp only [Entry.resolve,Entry.path];cases linked .. <;> rfl)

private theorem read_iff (scope : Scope) (locals : NameSet) (rs : List Entry) (initial out : RequiredUnits) :
    Read scope locals rs initial out occupied ↔ (∀ r ∈ rs, Eligible scope locals r occupied) ∧ out.names = installed rs initial.names ∧
      out.units.toList = initial.units.toList ++ rs.filterMap (supplied scope locals occupied) :=
  ⟨fun h => ⟨h.ready,h.names,h.sources⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

private theorem steps (rs : List Entry) (initial out : RequiredUnits) :
    rs.foldlM (step scope locals occupied) initial = .ok out ↔ Read scope locals rs initial out occupied := by
  induction rs generalizing initial with
  | nil =>
    cases initial; cases out
    simp [read_iff,installed,pure,Except.pure,Array.toList_inj,eq_comm]
  | cons r rs ih =>
    rw [List.foldlM_cons,bind_ok,step_eq]
    simp only [ih,read_iff,installed,List.foldl_cons,List.forall_mem_cons,List.filterMap_cons]
    cases local_ : locals.contains r.owner.origin <;> cases selected : r.resolve scope occupied <;>
      simp [local_,selected,Except.map,Eligible,External,Std.HashSet.mem_iff_contains,supplied,Except.toOption,
        List.append_assoc]

theorem load_iff (scope : Scope) (locals : NameSet) (out : RequiredUnits) {occupied : NameSet} :
    RequiredUnits.load scope locals occupied = .ok out ↔ Read scope locals (entries scope) {} out occupied := by rw [loading,steps]

theorem Read.input (h : Read scope locals (entries scope) {} out occupied) (path : String) (u : ParsedModule) :
    (path,u) ∈ out.units ↔ ∃ r ∈ entries scope, External locals r ∧ r.path occupied = path ∧ r.resolve scope occupied = .ok u := by
  rw [←Array.mem_toList,h.sources]
  simp [supplied_iff]

open Vive.Surface.Package.RequiredUnits (virtualFile)
open Std (HashSet)

theorem original_file {occupied : HashSet String} (free : stem ++ ".vive" ∉ occupied) :
    virtualFile occupied stem = stem ++ ".vive" := by
  rw [virtualFile, if_neg (fun h => free (HashSet.mem_iff_contains.mpr h))]

/-- A required unit uses a filename outside the local source set.
    Repeated collisions extend the stem until a free name is found. -/
theorem fresh_file (occupied : HashSet String) (stem : String) :
    (stem ++ ".vive").length ≤ (virtualFile occupied stem).length ∧ virtualFile occupied stem ∉ occupied := by
  fun_induction virtualFile occupied stem with
  | case1 occupied stem file hit ih =>
    have longer : file.length < (virtualFile (occupied.erase file) (stem ++ ".import")).length := by
      have len := ih.1
      simp only [String.length_append] at len
      change (stem ++ ".vive").length < _
      rw [String.length_append]
      have inc : ".import".length = 7 := rfl
      omega
    rw [virtualFile, if_pos (show occupied.contains (stem ++ ".vive") from hit)]
    refine ⟨Nat.le_of_lt longer,?_⟩
    intro mem
    have apart : file ≠ virtualFile (occupied.erase file) (stem ++ ".import") :=
      fun eq => Nat.ne_of_lt longer (congrArg String.length eq)
    exact ih.2 (HashSet.mem_erase.mpr ⟨by simpa using apart,mem⟩)
  | case2 occupied stem file miss =>
    rw [virtualFile, if_neg (show ¬occupied.contains (stem ++ ".vive") from miss)]
    exact ⟨Nat.le_refl _,fun hit => miss (HashSet.mem_iff_contains.mp hit)⟩
theorem Read.available (h : Read scope locals (entries scope) {} out occupied) (member : (p,u) ∈ out.units) : p ∉ occupied := by
  obtain ⟨r,_,_,rfl,_⟩ := (h.input ..).mp member
  exact (fresh_file _ _).2

private theorem installed_names (rs : List Entry) (ns : NameSet) (key : String) :
    key ∈ installed rs ns ↔ key ∈ ns ∨ ∃ r ∈ rs, r.key = key := by
  induction rs generalizing ns with
  | nil => simp [installed]
  | cons r rs ih =>
    change key ∈ installed rs (ns.insert r.key) ↔ _
    rw [ih]
    simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [or_comm (a := r.key = key),or_assoc]

theorem Read.registered (h : Read scope locals (entries scope) {} out occupied) (key : String) :
    out.names.contains key = true ↔ ∃ r ∈ entries scope, r.key = key := by
  rw [←Std.HashSet.mem_iff_contains,h.names,installed_names]
  simp

end ViveProofs.Inference.Package.Workers
