-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.BankWrites.Positions
import Vive.Core.Instantiation.ReachProof

/-! Projecting one slot of the mutable index gives its direct-write
    test and all positional forwarding uses in reverse source order. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects

abbrev Sites := List (Instr × Nat)

def argumentsAt (sites : Sites) (i : Nat) :=
  (sites.flatMap (fun k => peers i k.1)).reverse

def clear (arity i : Nat) (sites : Sites) :=
  sites.all (fun ins => !(writes arity ins.1).contains i)

private theorem scan (bound : i < arity) (xs : Sites) (prev : Slots) :
    row (xs.foldl (observe body arity) prev) i =
      if clear arity i xs then (row prev i).map (argumentsAt xs i ++ ·) else none := by
  induction xs generalizing prev with
  | nil => simp [clear,argumentsAt]
  | cons site sites ih =>
    obtain ⟨ins,pc⟩ := site
    rw [List.foldl_cons,ih,observe_iff bound]
    by_cases use_ : i ∈ writes arity ins
    · simp [use_,clear]
    have no : (writes arity ins).contains i = false := by simpa using use_
    have next : clear arity i ((ins,pc)::sites) = clear arity i sites := by
      change (!(writes arity ins).contains i && clear arity i sites) = _
      rw [no]; rfl
    rw [next]
    simp [argumentsAt,use_,List.append_assoc,Function.comp_def]

private theorem size_fold {step : Slots → α → Slots} (xs : List α) (prev : Slots)
    (bound : ∀ rows x, (step rows x).size = rows.size) : (xs.foldl step prev).size = prev.size := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons,ih,bound]

private theorem size_initial (arity : Nat) (imports) : (initial arity imports).size = arity := by
  unfold initial
  rw [size_fold _ _ (by simp)]
  simp

private theorem size_observe (body : Array Line) (arity : Nat) (rows : Slots) (site) :
    (observe body arity rows site).size = rows.size := by
  have write_ pc r i : (localWrite body arity pc r i).size = r.size := by unfold localWrite; split <;> simp
  have pass_ dest r i : (pass arity dest r i).size = r.size := by obtain ⟨a,b⟩ := i; dsimp only [pass]; split <;> simp
  obtain ⟨ins,pc⟩ := site
  unfold observe
  dsimp only
  split
  · rw [size_fold _ _ (pass_ _),size_fold _ _ (write_ _)]
  · rw [size_fold _ _ (write_ _)]

theorem size (ok : uses q = .ok rows) : rows.size = q.decl.args.length := by
  unfold uses at ok
  dsimp only at ok
  split at ok
  · cases ok; simp
  · simp only [pure_bind,CheckedProc.foldReachable_eq] at ok
    obtain ⟨_,_,done⟩ := Result.bind_ok ok
    cases done
    rw [size_fold _ _ (size_observe _ _),size_initial]

def Clean (q : CheckedProc) (i : Nat) (sites : Sites) :=
  q.decl.isMethod = false ∧ i < q.decl.args.length ∧ i ∉ inherited q ∧ ∀ k ∈ sites, i ∉ writes q.decl.args.length k.1

def Routes (q : CheckedProc) (i : Nat) (xs : List Formal) :=
  ∃ sites, q.reachable = .ok sites ∧ Clean q i sites ∧ xs = argumentsAt sites i

private theorem edge_row (q : CheckedProc) (sites : Sites) (i : Nat) (lim : i < q.decl.args.length)
    (local_ : q.decl.isMethod = false) :
    let prev := initial q.decl.args.length (inherited q)
    row (sites.foldl (observe q.decl.body q.decl.args.length) prev) i = some xs ↔
      Clean q i sites ∧ xs = argumentsAt sites i := by
  dsimp only
  rw [scan lim,seeded lim]
  unfold Clean
  have not_ : clear q.decl.args.length i sites ↔ ∀ k ∈ sites, i ∉ writes q.decl.args.length k.1 := by
    simp [clear,List.all_eq_true]
  rw [←not_]
  by_cases safe : i ∈ inherited q <;> by_cases used : clear q.decl.args.length i sites <;>
    simp [safe,used,lim,local_,eq_comm]

theorem uses_iff (q : CheckedProc) (i : Nat) (xs : List Formal) :
    (∃ rows, uses q = .ok rows ∧ rows[i]? = some (.ok xs)) ↔ Routes q i xs := by
  constructor
  · rintro ⟨rows,ok,hit⟩
    have lim : i < q.decl.args.length := by rw [←size ok]; exact (Array.getElem?_eq_some_iff.mp hit).1
    unfold uses at ok
    dsimp only at ok
    split at ok
    · cases ok; simp [lim] at hit
    rename_i local_
    simp only [pure_bind,CheckedProc.foldReachable_eq] at ok
    obtain ⟨sites,run,done⟩ := Result.bind_ok ok
    cases done
    exact ⟨_,run,(edge_row q sites i lim (Bool.eq_false_iff.mpr local_)).mp (row_iff.mpr hit)⟩
  · rintro ⟨sites,ran,good,eq⟩
    have value := (edge_row q sites i good.2.1 good.1).mpr ⟨good,eq⟩
    simp only [uses,CheckedProc.foldReachable_eq,good.1,ran,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,row_iff.mp value⟩

end ViveProofs.Packages.BankWrites
