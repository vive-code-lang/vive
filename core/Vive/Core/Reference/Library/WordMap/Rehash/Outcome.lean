-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Rehash.Model

/-! Stage a replacement backing before transferring any pair. Reusing
    the current width bypasses allocation. Denial preserves the map. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Rehash
variable {t : Table K}

variable {K : Type} [KeyForm K] [DecidableEq K] {t : Table K}

structure Result (K : Type := UInt64) where
  ok : Bool
  table : Table K
  mem : Memory

def resize (t : Table K) (n : Nat) (policy : RunPolicy) (m : Memory) : Result K :=
  if n = t.width then ⟨true,t,m⟩
  else
    let (ok,m') := Reference.request policy m n
    if ok then ⟨true,t.rebuild n,t.disposed m'⟩ else ⟨false,t,m'⟩

def attempt (t : Table K) (n : Option Nat) (policy : RunPolicy) (m : Memory) : Result K :=
  match n with
  | none => ⟨false,t,m⟩
  | some n => resize t n policy m

theorem kept (t : Table K) (policy : RunPolicy) (m : Memory) :
    resize t t.width policy m = ⟨true,t,m⟩ := by simp [resize]

theorem denied (diff : n ≠ t.width) (alloc : Reference.request policy m n = (false,m')) :
    resize t n policy m = ⟨false,t,m'⟩ := by simp [resize,diff,alloc]

theorem resized (diff : n ≠ t.width) (alloc : Reference.request policy m n = (true,m')) :
    resize t n policy m = ⟨true,t.rebuild n,t.disposed m'⟩ := by simp [resize,diff,alloc]

def Legal (t : Table K) (opt : Option Nat) := ∀ n, opt = some n → Layout n ∧ t.len ≤ room n

def refusal (t : Table K) (opt : Option Nat) (policy : RunPolicy) (m : Memory) :=
  opt = none ∨ ∃ n, opt = some n ∧ n ≠ t.width ∧ (Reference.request policy m n).1 = false

theorem refuses (t : Table K) (opt : Option Nat) (policy : RunPolicy) (m : Memory) :
    (attempt t opt policy m).ok = false ↔ refusal t opt policy m := by
  cases opt with
  | none => simp [attempt,refusal]
  | some n =>
    by_cases e : n = t.width
    · simp [attempt,e,kept,refusal]
    · cases h : Reference.request policy m n with
      | mk ok m' => cases ok <;> simp [attempt,resize,refusal,e,h]

theorem unchanged (no : (attempt t opt policy m).ok = false) :
    (attempt t opt policy m).table = t := by
  rcases (refuses ..).mp no with eq | ⟨n,eq,ne,h⟩
  · rw [eq]; rfl
  · rw [eq,attempt,denied ne (Prod.ext h rfl)]

theorem accepted (v : t.Valid) (legal : Legal t opt) (ok : (attempt t opt policy m).ok = true) :
    ∃ n, opt = some n ∧ Table.Equivalent t (attempt t opt policy m).table n := by
  cases opt with
  | none => contradiction
  | some n =>
    refine ⟨n,rfl,?_⟩
    obtain ⟨layout,cap⟩ := legal n rfl
    unfold attempt at *
    by_cases same : n = t.width
    · subst n
      simp only [kept]
      exact ⟨v,rfl,rfl,fun _ => rfl⟩
    cases h : Reference.request policy m n with
    | mk allowed next =>
      cases allowed
      · simp [resize,same,h] at ok
      · simp only [resized same h]
        exact Table.rebuilt v.unique layout cap

theorem equivalent {policy : RunPolicy} {m : Memory} (v : t.Valid) (legal : Legal t opt) :
    let r := attempt t opt policy m
    r.table.Valid ∧ r.table.len = t.len ∧ ∀ k, r.table.get k = t.get k := by
  dsimp only
  cases h : (attempt t opt policy m).ok
  · rw [unchanged h]
    exact ⟨v,rfl,fun _ => rfl⟩
  · obtain ⟨_,_,eq⟩ := accepted v legal h
    exact ⟨eq.valid,eq.count,eq.lookup⟩

end Rehash

end Vive.Core.Reference.Library.WordMap
