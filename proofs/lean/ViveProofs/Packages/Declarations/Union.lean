-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import ViveProofs.Packages.Declarations.Order

/-! The loader compares a repeat against the first declaration value
    of that name. Fresh rows retain their source order. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core
open Vive.Compiler.Package (unionBy)
variable {α : Type} {key : α → String}

private abbrev State (α : Type) := MProd (Array α) (Std.HashMap String α)
private def put (s : State α) (key : α → String) (x : α) : State α := ⟨s.fst.push x,s.snd.insert (key x) x⟩
private def Memory (key : α → String) (seen : List α) (s : State α) := ∀ n, s.snd[n]? = find key seen n

private theorem previous (h : Memory key prior s) (seen : find key prior (key x) = some y) :
    Memory key (prior++[x]) s := by
  intro n
  rw [snoc,h n]
  by_cases use_ : key x = n
  · subst n; simp [seen]
  · simp [use_]

private theorem saved (h : Memory key prior s) (none_ : find key prior (key x) = none) :
    Memory key (prior++[x]) (put s key x) := by
  intro n
  rw [snoc]
  simp only [put,Std.HashMap.getElem?_insert,h n]
  by_cases use_ : key x = n
  · subst n; simp [none_]
  · simp [use_]

variable {β : Type} [BEq β] {value : α → β}

def Consistent (key : α → String) (value : α → β) (prior : List α) : List α → Prop
  | [] => True
  | x :: more =>
    (∀ first, find key prior (key x) = some first → value first == value x) ∧ Consistent key value (prior++[x]) more

private def next (key : α → String) (value : α → β) (x : α) (s : State α) : Result (ForInStep (State α)) :=
  match s.snd[key x]? with
  | some old =>
    if value old == value x then .ok (.yield s) else .error s!"conflicting package declaration '{key x}'"
  | _ => .ok (.yield (put s key x))

private def read (key : α → String) (value : α → β) (items : List α) (s : State α) : Result (List α) := do
  let ⟨out,_⟩ ← forIn items s (next key value)
  return out.toList

private theorem extend (ok : next key value x s = .ok (.yield state)) : read key value (x::xs) s = read key value xs state := by
  rw [read,List.forIn_cons,ok]
  rfl

private theorem stop (err : next key value x s = .error e) : read key value (x::xs) s = .error e := by
  rw [read,List.forIn_cons,err]; rfl

private theorem loop (ok : Memory key prior s) :
    read key value xs s = .ok out ↔ Consistent key value prior xs ∧ out = s.fst.toList ++ fresh key prior xs := by
  induction xs generalizing s prior with
  | nil =>
    cases s
    change Except.ok _ = Except.ok out ↔ _
    simp [Consistent,fresh,eq_comm]
  | cons x xs ih =>
    cases seen : find key prior (key x)
    · have did : next key value x s = .ok (.yield (put s key x)) := by simp [next,ok _,seen]
      rw [extend did,ih (saved ok seen)]
      simp [Consistent,seen,fresh,put]
    · rename_i y
      by_cases same : value y == value x
      · have did : next key value x s = .ok (.yield s) := by simp [next,ok _,seen,same]
        rw [extend did,ih (previous ok seen)]
        simp [Consistent,seen,fresh,same]
      · have err : next key value x s = .error s!"conflicting package declaration '{key x}'" := by
          simp [next,ok _,seen,same]
        rw [stop err]
        simp [Consistent,seen,same]

theorem merged : unionBy xs key value = .ok ys ↔ Consistent key value [] xs ∧ ys = ordered key xs := by
  change read key value xs ⟨#[],{}⟩ = .ok ys ↔ _
  exact loop (by simp [Memory,find])

namespace Directory
variable {α β σ : Type} {f : α → α} {R : σ → σ → Prop}

def Related (f : α → α) (s t : Std.HashMap String α) := ∀ n : String, t[n]? = (s[n]?).map f

theorem Related.empty : Related f {} {} := by intro k; simp
theorem Related.insert (ok : Related f s t) (n : String) (x : α) : Related f (s.insert n x) (t.insert n (f x)) := by
  intro k
  rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
  split
  · rfl
  · exact ok k

def Moves (R : σ → σ → Prop) (a b : Result (ForInStep σ)) :=
  (∃ e, a = .error e ∧ b = .error e) ∨ (∃ s t, a = .ok (.yield s) ∧ b = .ok (.yield t) ∧ R s t)

theorem scan (step : α → σ → Result (ForInStep σ)) (move : ∀ a s t, R s t → Moves R (step a s) (step (f a) t))
    (finish : σ → Result β) (g : β → β) (last : ∀ s t, R s t → finish t = (finish s).map g)
    (xs : List α) (ok : R s t) :
    (forIn (xs.map f) t step >>= finish) = (forIn xs s step >>= finish).map g := by
  induction xs generalizing s t with
  | nil => exact last _ _ ok
  | cons a xs ih =>
    rw [List.map_cons,List.forIn_cons,List.forIn_cons]
    rcases move a _ _ ok with ⟨_,h,k⟩ | ⟨_,_,h,k,next⟩
    · rw [h,k]; rfl
    · rw [h,k]; exact ih next

end Directory

open Directory
variable {f : α → α}

private def Match (f : α → α) (s t : State α) := t.fst = s.fst.map f ∧ Related f s.snd t.snd

private theorem move (named : ∀ x, key (f x) = key x) (kept : ∀ x, value (f x) = value x)
    (a : α) (s t : State α) (ok : Match f s t) : Moves (Match f) (next key value a s) (next key value (f a) t) := by
  simp only [next,named,ok.2 (key a)]
  cases s.snd[key a]? with
  | none =>
    right
    refine ⟨_,_,rfl,rfl,?_,?_⟩
    · simp [put,ok.1]
    · simp only [put,named]; exact ok.2.insert _ _
  | some b =>
    rw [show Option.map f (some b) = some (f b) from rfl]
    simp only [kept b,kept a]
    split
    · exact .inr ⟨_,_,rfl,rfl,ok⟩
    · exact .inl ⟨_,rfl,rfl⟩

theorem transport_rows (named : ∀ x, key (f x) = key x) (kept : ∀ x, value (f x) = value x) (xs : List α) :
    unionBy (xs.map f) key value = (unionBy xs key value).map (List.map f) := by
  let last := fun s : State α => (Except.ok s.fst.toList : Result (List α))
  have eq := scan (next key value) (move named kept) last (List.map f) (by
    intro s t h; simp only [last,h.1,Array.toList_map]; rfl) xs (s := ⟨#[],{}⟩) (t := ⟨#[],{}⟩) ⟨rfl,.empty⟩
  exact eq

end ViveProofs.Packages.Declarations
