-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import ViveProofs.Packages.Declarations.Order

/-! Repeated declarations keep the position of the first occurrence.
    The package reader compares projected values at that position. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core
open Vive.Compiler.Package (unionBy unionWith)
variable {α : Type} {key : α → String}

private abbrev State (α : Type) := MProd (Std.HashMap String Nat) (Array α)
private def put (s : State α) (n : String) (x : α) : State α :=
  ⟨s.fst.insert n s.snd.size,s.snd.push x⟩

private def Memory (key : α → String) (seen : List α) (s : State α) := ∀ n,
  match s.fst[n]? with
  | none => find key seen n = none
  | some i => ∃ h : i < s.snd.size, find key seen n = some s.snd[i]

private theorem previous (h : Memory key prior s) (seen : find key prior (key x) = some y) :
    Memory key (prior++[x]) s := by
  intro n
  have old := h n
  by_cases use_ : key x = n
  · subst n; simpa [snoc,seen] using old
  · simpa [snoc,use_] using old

private theorem saved (h : Memory key prior s) (none_ : find key prior (key x) = none) :
    Memory key (prior++[x]) (put s (key x) x) := by
  intro n
  simp only [put,Std.HashMap.getElem?_insert,snoc]
  by_cases use_ : key x = n
  · subst n; simp [none_]
  · have old := h n
    cases hit : s.fst[n]? with
    | none => simpa [hit,use_] using old
    | some i =>
      rw [hit] at old
      obtain ⟨lt,row⟩ := old
      simp [use_,row,Array.getElem_push,lt]; omega

private def step (key : α → Result String) (merge : α → α → Result α)
    (x : α) (s : State α) : Result (ForInStep (State α)) := do
  let n ← key x
  if let some i := s.fst[n]? then
    return .yield ⟨s.fst,← s.snd.modifyM i (merge · x)⟩
  return .yield (put s n x)

variable {β : Type} [BEq β] {value : α → β}

def Consistent (key : α → String) (value : α → β) (prior : List α) : List α → Prop
  | [] => True
  | x :: more =>
    (∀ first, find key prior (key x) = some first → value first == value x) ∧ Consistent key value (prior++[x]) more

private def next (key : α → String) (value : α → β) :=
  step (.ok ∘ key) fun old x =>
    if value old == value x then .ok old else .error s!"conflicting package declaration '{key x}'"

private def read (key : α → String) (value : α → β) (items : List α) (s : State α) : Result (List α) := do
  let ⟨_,out⟩ ← forIn items s (next key value)
  return out.toList

private theorem extend (ok : next key value x s = .ok (.yield state)) : read key value (x::xs) s = read key value xs state := by
  rw [read,List.forIn_cons,ok]
  rfl

private theorem stop (err : next key value x s = .error e) : read key value (x::xs) s = .error e := by
  rw [read,List.forIn_cons,err]; rfl

private theorem loop (ok : Memory key prior s) :
    read key value xs s = .ok out ↔ Consistent key value prior xs ∧ out = s.snd.toList ++ fresh key prior xs := by
  induction xs generalizing s prior with
  | nil =>
    cases s
    change Except.ok _ = Except.ok out ↔ _
    simp [Consistent,fresh,eq_comm]
  | cons x xs ih =>
    have seen := ok (key x)
    cases hit : s.fst[key x]? <;> rw [hit] at seen
    · have did : next key value x s = .ok (.yield (put s (key x) x)) := by simp [next,step,bind,Except.bind,pure,Except.pure,hit]
      rw [extend did,ih (saved ok seen)]
      simp [Consistent,seen,fresh,put]
    · rename_i i
      obtain ⟨lt,seen⟩ := seen
      by_cases same : value s.snd[i] == value x
      · have did : next key value x s = .ok (.yield s) := by
          simp [next,step,bind,Except.bind,pure,Except.pure,hit,Array.modifyM,lt,same]
        rw [extend did,ih (previous ok seen)]
        simp [Consistent,seen,fresh,same]
      · have err : next key value x s = .error s!"conflicting package declaration '{key x}'" := by
          simp [next,step,bind,Except.bind,pure,Except.pure,hit,Array.modifyM,lt,same]
        rw [stop err]
        simp [Consistent,seen,same]

theorem merged : unionBy xs key value = .ok ys ↔ Consistent key value [] xs ∧ ys = ordered key xs := by
  change read key value xs ⟨{},#[]⟩ = .ok ys ↔ _
  exact loop (by simp [Memory,find])

variable {f : α → α}

private theorem modify_map (fn other : α → Result α) (same : ∀ x, other (f x) = (fn x).map f)
    (rows : Array α) (i : Nat) :
    (rows.map f).modifyM i other = (rows.modifyM i fn).map (Array.map f) := by
  unfold Array.modifyM
  by_cases inside : i < rows.size
  · simp only [Array.size_map,inside,↓reduceDIte,Array.getElem_map,same]
    cases fn rows[i] <;> simp [bind,Except.bind,pure,Except.pure,Except.map,Array.map_set]
  · simp [inside,Except.map,pure,Except.pure]

variable {get : α → Result String} {merge : α → α → Result α}

/-- Image erasure preserves the name index and acts pointwise on its rows. -/
theorem transport (named : ∀ x, get (f x) = get x)
    (same : ∀ a b, merge (f a) (f b) = (merge a b).map f) (xs : List α) :
    unionWith (xs.map f) get merge = (unionWith xs get merge).map (List.map f) := by
  let lift := fun s : State α => (⟨s.fst,s.snd.map f⟩ : State α)
  let run := fun (xs : List α) s => forIn xs s (step get merge)
  have aux (s : State α) : run (xs.map f) (lift s) = (run xs s).map lift := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih =>
      simp only [run,List.map_cons,List.forIn_cons,step,named]
      cases get a with
      | error e => rfl
      | ok n =>
        simp only [bind,Except.bind,lift]
        cases s.fst[n]? with
        | none =>
          simp only [put,Array.size_map,←Array.map_push,pure,Except.pure]
          exact ih (put s n a)
        | some i =>
          dsimp only
          rw [modify_map (merge · a) (merge · (f a)) (fun y => same y a)]
          cases s.snd.modifyM i (merge · a) with
          | error e => rfl
          | ok c => exact ih ⟨s.fst,c⟩
  let start : State α := ⟨{},#[]⟩
  let finish := fun s : State α => (Except.ok s.snd.toList : Result (List α))
  change run (xs.map f) (lift start) >>= finish = (run xs start >>= finish).map (List.map f)
  rw [aux]
  cases run xs start <;> simp [bind,Except.bind,Except.map,finish,lift]

theorem transport_rows (named : ∀ x, key (f x) = key x) (kept : ∀ x, value (f x) = value x) (xs : List α) :
    unionBy (xs.map f) key value = (unionBy xs key value).map (List.map f) := by
  unfold unionBy
  apply transport
  · simp [named]
  · intro a b; simp only [kept,named]; split <;> rfl

end ViveProofs.Packages.Declarations
