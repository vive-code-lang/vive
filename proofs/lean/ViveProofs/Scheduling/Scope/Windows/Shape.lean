-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Admission

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

abbrev Window := Token × Option Token × Token

/-- A named cut or literal zero is the lower end of a window. -/
inductive Lower : Expr → Option Token → Prop where
  | named : Lower (.name t) (some t)
  | zero : Lower (.literal s 0) none

/-- A mutable worker receives one window argument. The root and
    upper bound are named lexical bindings. -/
inductive Capture : Worker → Window → Prop where
  | call (worker : w.call = .call name args)
      (sole : args.filter (fun e => e matches .window ..) = #[.window (.name root) site first (.name stop)])
      (lower : Lower first lo) : Capture w (root,lo,stop)

theorem capture_iff : window? w = some x ↔ Capture w x := by
  constructor
  · intro ok
    unfold window? at ok
    split at ok <;> try contradiction
    rename_i name args call
    split at ok <;> try contradiction
    rename_i root site first stop sole
    have only := (single_iff _ _).mp sole
    split at ok <;> cases ok
    · exact .call call only .zero
    · exact .call call only .named
  · rintro ⟨decl,sole,lower⟩
    unfold window?
    rw [decl]
    dsimp only
    erw [(single_iff ..).mpr sole]
    cases lower <;> rfl

inductive Captured : List Worker → List Window → Prop where
  | nil : Captured [] []
  | more (worker : Capture w x) (rest : Captured ws xs) : Captured (w :: ws) (x :: xs)

theorem Captured.count (h : Captured ws xs) : ws.length = xs.length := by induction h <;> simp_all

theorem Captured.origin {i : Nat} (h : Captured ws xs) (hit : ws[i]? = some w) :
    ∃ x, xs[i]? = some x ∧ Capture w x := by
  induction h generalizing i with
  | nil => simp at hit
  | more child rest ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,child⟩
    | succ n => exact ih hit

private theorem list_iff {ws : List Worker} : ws.mapM window? = some xs ↔ Captured ws xs := by
  constructor
  · intro h
    induction ws generalizing xs with
    | nil => cases h; exact .nil
    | cons w ws ih =>
      rw [List.mapM_cons] at h
      cases first : window? w <;> simp [first] at h
      cases rest : ws.mapM window? <;> simp [rest] at h
      cases h
      exact .more (capture_iff.mp first) (ih rest)
  · intro trace
    induction trace with
    | nil => rfl
    | more first _ ih => rw [List.mapM_cons,capture_iff.mpr first,ih]; rfl

theorem captured_iff {ws : Array Worker} : ws.mapM window? = some xs ↔ Captured ws.toList xs.toList := by
  obtain ⟨ws⟩ := ws
  obtain ⟨xs⟩ := xs
  rw [List.mapM_toArray,← list_iff]
  cases ws.mapM window? <;> simp

abbrev Cut := Token × Token × Token

/-- Remember each adjacent pair of endpoints, with the root of
    the next window. The final endpoint is the partition extent. -/
inductive Joins : Token → List Window → List Cut → Token → Prop where
  | last : Joins width [] [] width
  | next (tail : Joins hi ws cs extent) :
    Joins prev ((root,some lo,hi)::ws) ((root,prev,lo)::cs) extent

theorem Joins.count (h : Joins first ws cuts width) : ws.length = cuts.length := by induction h <;> simp_all

abbrev Gather := MProd (Array Cut) Token

def edge : Window → Gather → Option (ForInStep Gather)
  | (root,lower,hi),r => match lower with
    | some lo => some (.yield ⟨r.1.push (root,r.2,lo),hi⟩)
    | none => none

def gather (xs : Array Window) (first : Token) : Option Gather := forIn xs ⟨#[],first⟩ edge

private theorem gathered {xs : List Window} {prior : Array Cut}
    (ok : forIn xs ⟨prior,first⟩ edge = some ⟨cuts,extent⟩) :
    ∃ more, Joins first xs more extent ∧ cuts.toList = prior.toList ++ more := by
  induction xs generalizing prior first with
  | nil => cases ok; exact ⟨[],.last,by simp⟩
  | cons w ws ih =>
    obtain ⟨root,lo,hi⟩ := w
    rw [List.forIn_cons] at ok
    cases lo
    · contradiction
    · obtain ⟨ys,tail,same⟩ := ih ok
      exact ⟨_::ys,.next tail,by simpa [List.append_assoc] using same⟩

private theorem follows (h : Joins first xs more extent) (prior : Array Cut) :
    forIn xs ⟨prior,first⟩ edge = some ⟨prior ++ more.toArray,extent⟩ := by
  induction h generalizing prior with
  | last => simp
  | next _ ih =>
    rw [List.forIn_cons]
    simp [edge,ih]

theorem gather_iff : gather xs first = some ⟨cuts,extent⟩ ↔ Joins first xs.toList cuts.toList extent := by
  unfold gather
  rw [← Array.forIn_toList]
  constructor
  · intro ok
    obtain ⟨_,tail,eq⟩ := gathered ok
    rw [eq]
    exact tail
  · intro h
    simpa using follows h #[]

end ViveProofs.Scheduling.Scope.Windows
