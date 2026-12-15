-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs.Permissions
import Vive.Analysis.Reachable

/-! The reverse loan graph has finitely many conditions even across recursive calls. -/
namespace ViveProofs.Packages.Loans
open Vive.Core Vive.Analysis.Reachable

/-- With no slot, a condition is mandatory for the whole procedure. -/
abbrev Key := String × Option Nat
/-- With no parameter, a destination is already present in fixed storage. -/
abbrev Param := Option Nat
abbrev Access := Key × Param
abbrev Arguments := Array (Thunk (List Param))
abbrev Caller := Key × Arguments
abbrev Edges := Std.HashMap Key (List Caller)

def expand (vars : Arguments) (param : Param) :=
  param.elim [none] fun j => (vars[j]?.map Thunk.get).get!

def next (edges : Edges) (required : Std.HashSet Key) : Access → List Access := fun (key,param) =>
  let via := (edges.getD key []).flatMap fun (caller,vars) => (expand vars param).map (caller,·)
  if required.contains key then ((key.1,none),param) :: via else via

private theorem expand_finite (vars : Arguments) :
    ∃ domain : List Param, ∀ param, expand vars param ⊆ domain := by
  let shapes := none :: vars.toList.map some
  let domain := (none : Param) :: shapes.flatMap fun t => (t.map Thunk.get).get!
  refine ⟨domain,?_⟩
  intro param value mem
  cases param with
  | none =>
    simp [expand] at mem
    simp [mem,domain]
  | some j =>
    have arg : vars[j]? ∈ shapes := by
      cases h : vars[j]? with
      | none => simp [shapes]
      | some t =>
        have hit : t ∈ vars.toList := List.mem_of_getElem? (by simpa using h)
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,hit,rfl⟩)
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,arg,mem⟩)

private theorem calls_finite (rows : List Caller) :
    ∃ domain : List Access, ∀ k args, (k,args) ∈ rows →
      ∀ param dep, dep ∈ expand args param → (k,dep) ∈ domain := by
  induction rows with
  | nil => exact ⟨[],by simp⟩
  | cons row more ih =>
    obtain ⟨caller,vars⟩ := row
    obtain ⟨a,ha⟩ := expand_finite vars
    obtain ⟨b,hb⟩ := ih
    refine ⟨a.map (caller,·) ++ b,?_⟩
    intro k args member param dep used
    rcases List.mem_cons.mp member with eq | rest
    · cases eq
      exact List.mem_append_left _ (List.mem_map.mpr ⟨dep,ha _ used,rfl⟩)
    · exact List.mem_append_right _ (hb _ _ rest _ _ used)

private theorem rows (edges : Edges) (mem : arg ∈ edges.getD key []) :
    arg ∈ edges.toList.flatMap Prod.snd := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at mem
  cases h : edges[key]? with
  | none => simp [h] at mem
  | some xs =>
    rw [h] at mem
    exact List.mem_flatMap.mpr ⟨(key,xs),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,mem⟩

/-- A transferred condition comes from a written type argument or a fixed
    destination. Marking a declared read as mandatory is idempotent. -/
private theorem finite (roots : List Access) (edges : Edges) (required : Std.HashSet Key) :
    ∃ seen, reachableFromRoots roots (fun k => .ok (next edges required k)) = .ok seen := by
  obtain ⟨domain,include_⟩ := calls_finite (edges.toList.flatMap Prod.snd)
  let mark : Access → Access := fun k => ((k.1.1,none),k.2)
  let all := roots ++ domain
  let allowed := all ++ all.map mark
  have closure : ∀ k ∈ allowed, mark k ∈ allowed := by
    intro k h
    rcases List.mem_append.mp h with direct | marked
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨k,direct,rfl⟩)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp marked
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  apply admits_iff_finite_solution.mpr
  refine ⟨allowed, fun k hit => List.mem_append_left _ (List.mem_append_left _ hit), ?_⟩
  rintro ⟨key,param⟩ hit
  refine ⟨_,rfl,?_⟩
  let via := (edges.getD key []).flatMap fun (caller,vars) => (expand vars param).map (caller,·)
  have forward : ∀ c ∈ via, c ∈ allowed := by
    intro c hc
    obtain ⟨⟨caller,vars⟩,row,out⟩ := List.mem_flatMap.mp hc
    obtain ⟨value,hv,rfl⟩ := List.mem_map.mp out
    exact List.mem_append_left _ (List.mem_append_right _ (include_ _ _ (rows edges row) _ _ hv))
  change ∀ c ∈ (if required.contains key then mark (key,param) :: via else via), c ∈ allowed
  split
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact closure _ hit
    · exact forward _ rest
  · exact forward

private def add (out : StorageInputs.Loans) : Access → StorageInputs.Loans
  | (key,param) => out.alter key fun vars => some (param :: vars.getD [])

private def solve (seeds : List Access) (edges : Edges) (required : Std.HashSet Key) :=
  let seen := (reachableFromRoots seeds (fun k => .ok (next edges required k))).toOption.getD []
  seen.foldl add {}

private theorem collected (seen : List Access) (out : StorageInputs.Loans) :
    i ∈ (seen.foldl add out).getD key [] ↔ (key,i) ∈ seen ∨ i ∈ out.getD key [] := by
  induction seen generalizing out with
  | nil => simp
  | cons fact rest ih =>
    obtain ⟨k,j⟩ := fact
    rw [List.foldl_cons,ih,List.mem_cons,add,Std.HashMap.getD_alter]
    by_cases same : k = key
    · subst k
      simp [Std.HashMap.getD_eq_getD_getElem?,or_comm,or_left_comm,or_assoc]
    · simp [same,Ne.symm same]

private theorem reaches (seeds : List Access) (edges : Edges) (required : Std.HashSet Key) :
    i ∈ (solve seeds edges required).getD key [] ↔
      Reach seeds (fun k => .ok (next edges required k)) (key,i) := by
  obtain ⟨seen,ok⟩ := finite seeds edges required
  simp only [solve,ok,Except.toOption,Option.getD_some,collected]
  simpa using (reachableFromRoots_exact ok).2.1 (key,i)

private theorem condition (granted : StorageInputs.permission? facts name slot input = some g) :
    g.position = input ∧
      ∀ p, p ∈ facts.getD (name,some slot) [] ↔ ∃ i ∈ g.withoutDestinations, p = some i := by
  simp [StorageInputs.permission?,guard,Option.bind_eq_some] at granted
  obtain ⟨valid,rfl⟩ := granted
  refine ⟨rfl,?_⟩
  intro p
  cases p with
  | none => simp [valid]
  | some i => simp [List.mem_filterMap]

theorem published (granted : g ∈ StorageInputs.permissions ({} : StorageInputs.Reader p) q) :
    k ∈ (StorageInputs.parameterLoans p).getD (q.decl.name,some g.position) [] ↔
      ∃ i ∈ g.withoutDestinations, k = some i := by
  obtain ⟨⟨s,i⟩,_,pass⟩ := List.mem_filterMap.mp granted
  simp [guard,and_assoc,Option.bind_eq_some] at pass
  obtain ⟨_,_,encoded⟩ := pass
  obtain ⟨pos,ok⟩ := condition encoded
  rw [pos]
  exact ok k

def seeds (p : Checked) :=
  if p.arenaReads?.isSome then p.procs.flatMap (StorageInputs.openLoans (Record.byName p.records)) else []

def declared (p : Checked) : Std.HashSet Key := Std.HashSet.ofList <| p.procs.flatMap fun q =>
  q.decl.requiredReadOnly.map fun i => (q.decl.name,some i)

def consequences (p : Checked) (stop : String → Bool) : Access → Result (List Access) :=
  fun k => .ok (next (StorageInputs.callers (Record.byName p.records) p stop) (declared p) k)

def Inferred (p : Checked) (stop : String → Bool) := Reach (seeds p) (consequences p stop)

private theorem noPath (h : Reach [] f (k : Access)) : False := by
  induction h with
  | root hit => contradiction
  | step _ _ _ ih => exact ih

/-- The computed conditions are exactly the reversed paths from shared
    loans, ending at an input or a mandatory requirement. -/
theorem inferred (p : Checked) (stop : String → Bool) :
    i ∈ (StorageInputs.parameterLoans p stop).getD key [] ↔ Inferred p stop (key,i) := by
  unfold StorageInputs.parameterLoans Inferred seeds
  by_cases enabled : p.arenaReads?.isSome
  · simp only [enabled,↓reduceIte]
    let roots := p.procs.flatMap (StorageInputs.openLoans (Record.byName p.records))
    change i ∈ (if roots.isEmpty then ({} : StorageInputs.Loans) else
      solve roots (StorageInputs.callers (Record.byName p.records) p stop) (declared p)).getD key [] ↔
      Reach roots (consequences p stop) (key,i)
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      simp
      exact noPath
    · exact reaches _ _ _
  · simp only [enabled,↓reduceIte]
    change i ∈ ({} : StorageInputs.Loans).getD key [] ↔ Reach [] _ (key,i)
    simp
    exact noPath

end ViveProofs.Packages.Loans
