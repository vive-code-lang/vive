-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Tail

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

@[simp] theorem single_iff (xs : Array α) (x : α) : single? xs = some x ↔ xs = #[x] := by
  by_cases h : xs.size = 1
  · obtain ⟨a,rfl⟩ := Array.size_eq_one_iff.mp h
    simp [single?]
  · simp [single?,h]
    intro one
    subst xs
    contradiction

/-- One child binding at the beginning of the scope. The propagation
    operator handles launch refusal. The spawned body returns one
    expression and names the enclosing group. -/
inductive Launch (group : Token) : Stmt → Worker → Prop where
  | bind (same : target.text = group.text) :
    Launch group (.bind name none (.propagate op (.spawn target #[.ret site (some call)]))) ⟨name,none,call⟩

def Starts : Stmt → Prop
  | .bind _ none (.propagate _ (.spawn ..)) => True
  | _ => False

theorem launch_iff : launch? path group st = .ok (some w) ↔ Launch group st w := by
  constructor
  · intro success
    unfold launch? at success
    split at success
    next =>
      split at success <;> split at success <;> try cases success
      rename_i site call only same
      have eq := (single_iff _ _).mp only
      rw [eq]
      exact .bind (by simp_all)
    next => cases success
  · rintro ⟨same⟩
    simp [launch?,same,single?]; rfl

theorem stop_iff : launch? path group st = .ok none ↔ ¬ Starts st := by
  unfold launch? Starts
  split
  · split <;> split <;> simp [failAt,bind,Except.bind,pure,Except.pure]
  · simp [pure,Except.pure]

/-- The maximal leading sequence of launches in source order. A
    malformed statement with the shape of a launch fails admission. -/
inductive Leading (group : Token) : List Stmt → List Worker → Prop where
  | nil : Leading group [] []
  | stop (ordinary : ¬ Starts s) : Leading group (s :: body) []
  | more (child : Launch group s w) (rest : Leading group body ws) :
      Leading group (s :: body) (w :: ws)

private def collect (path : String) (group : Token) (st : Stmt) (children : Array Worker) :
    Except String (ForInStep (Array Worker)) := do
  let some w ← launch? path group st | return .done children
  return .yield (children.push w)

private theorem found {body : List Stmt} (ok : forIn body init (collect path group) = .ok ws) :
    ∃ more, Leading group body more ∧ ws.toList = init.toList ++ more := by
  induction body generalizing init with
  | nil => cases ok; exact ⟨[],.nil,by simp⟩
  | cons st body ih =>
    rw [List.forIn_cons,collect] at ok
    cases child : launch? path group st <;> rw [child] at ok
    · contradiction
    next w =>
      cases w with
      | none => cases ok; exact ⟨[],.stop (stop_iff.mp child),by simp⟩
      | some x =>
        obtain ⟨more,tail,same⟩ := ih ok
        exact ⟨x :: more,.more (launch_iff.mp child) tail,by simpa [List.append_assoc] using same⟩

private theorem read (xs : Leading group body ws) :
    forIn body init (collect path group) = .ok (init ++ ws.toArray) := by
  induction xs generalizing init with
  | nil => simp; rfl
  | stop ordinary => rw [List.forIn_cons,collect,stop_iff.mpr ordinary]; simp; rfl
  | more child rest ih =>
    rw [List.forIn_cons,collect,launch_iff.mpr child]
    simp only [pure,Except.pure,bind,Except.bind,ih]
    congr 1
    apply Array.toList_inj.mp
    simp

theorem launches_iff : launches path group body = .ok children ↔ Leading group body.toList children.toList := by
  have loop : launches path group body = forIn body.toList #[] (collect path group) := by
    unfold launches
    simp only [Array.forIn_toList,pure_bind,bind_pure]
    rfl
  rw [loop]
  constructor
  · intro ok
    obtain ⟨more,leading,same⟩ := found ok
    rw [same]
    exact leading
  · intro xs
    simpa using read (path := path) (init := #[]) xs

theorem Leading.origin {i : Nat} (h : Leading group body ws) (picked : ws[i]? = some w) :
    ∃ st, body[i]? = some st ∧ Launch group st w := by
  induction h generalizing i with
  | nil | stop => simp at picked
  | more child rest ih =>
    cases i with
    | zero => cases picked; exact ⟨_,rfl,child⟩
    | succ n => exact ih picked

theorem Leading.maximal (h : Leading group body ws) : ws.length ≤ body.length ∧
    ∀ st, body[ws.length]? = some st → ¬Starts st := by
  induction h <;> simp_all

end ViveProofs.Scheduling.Scope
