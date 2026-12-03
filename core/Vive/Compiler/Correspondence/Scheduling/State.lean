-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Plan

/-! Relate the two sides of a live scheduler tree. Frames remember
    paired PCs. Saved callers remember both ordinary exits, while a
    parent waiting on two children remembers all four continuations.
    The remaining state, including resources and bank identities, agrees. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World)
open Machine (Continuation)

section
variable {p q : Checked} {names : List String} {a b : CheckedProc} {i j : Nat}

theorem Header.locals (h : Header a b) : a.decl.locals.length = b.decl.locals.length := by
  simpa using congrArg Array.size h.1.2.2.2.2

theorem Header.capabilities (h : Header a b) : a.decl.capabilities = b.decl.capabilities :=
  h.1.2.2.2.1

theorem Header.type (h : Header a b) (n : Nat) :
    a.decl.slots[n]!.ty = b.decl.slots[n]!.ty := by
  have slot := congrArg (fun xs : List Link.Place => (xs[n]?).map (·.ty)) h.1.2.1
  simp only [Link.places, List.getElem?_map] at slot
  rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD]
  cases left : a.decl.slots[n]? <;> cases right : b.decl.slots[n]? <;> simp_all

structure Site (p : Checked) (names : List String) (a b : CheckedProc) (i j : Nat) : Prop where
  body : Body p names a b
  local_ : a.decl.nativeLeaf = none
  at_ : Point p names a b i j

theorem Site.rule (s : Site p names a b i j) :
    Rule p names a b i j (Site p names a b) := by
  have next {x y} (h : Point p names a b x y) : Site p names a b x y :=
    ⟨s.body, s.local_, h⟩
  cases s.body.entered s.local_ i j s.at_ with
  | jump l r h => exact .jump l r (next h)
  | ret l r => exact .ret l r
  | fault l r => exact .fault l r
  | work l r op call y n => exact .work l r op call (next y) (next n)
  | fork l r u v workers no cases_ =>
    exact .fork l r u v workers (fun h => next (no h)) (fun x y => next (cases_ x y))

theorem Body.start (body : Body p names a b) (local_ : a.decl.nativeLeaf = none) :
    Site p names a b 0 0 := ⟨body,local_,.root (by simp)⟩

theorem Certificate.worker (c : Certificate p q root) (name : String)
    (here : name ∈ c.names) (local_ : localWorker p name) :
    ∃ a b, p.findProc? name = some a ∧ q.findProc? name = some b ∧ Site p c.names a b 0 0 := by
  obtain ⟨a,b,l,r,body⟩ := c.lookup name here
  exact ⟨a,b,l,r,body.start (by simpa only [localWorker,l,Option.any_some,Option.isNone_iff_eq_none] using local_)⟩

theorem Certificate.root (c : Certificate p q name)
    (before : p.findProc? name = some a) (after : q.findProc? name = some b) :
    Site p c.names a b 0 0 := by
  simpa only [before,after,Option.some.injEq,exists_and_left,exists_eq_left'] using
    c.worker name c.entry c.local_

end

inductive Stack (p : Checked) (names : List String) :
    List Continuation → List Continuation → Prop where
  | nil : Stack p names [] []
  | push (yes : Site p names a b y y') (no : Site p names a b n n') (rest : Stack p names ks ls) :
      Stack p names
        (⟨⟨a,i,slots⟩,args,parents,y,n⟩::ks) (⟨⟨b,j,slots⟩,args,parents,y',n'⟩::ls)

inductive Activations (p : Checked) (names : List String) : Activation → Activation → Prop where
  | at_ (site : Site p names a b i j) (saved : Stack p names ks ls) :
      Activations p names ⟨⟨a,i,s⟩,ks,held,banks,rest⟩ ⟨⟨b,j,s⟩,ls,held,banks,rest⟩

structure Joins (p : Checked) (names : List String) (a b : CheckedProc) (s t : Parallel.Site) : Prop where
  left : s.left = t.left
  right : s.right = t.right
  resume : ∀ u v, Site p names a b (s.continuation u v) (t.continuation u v)

inductive Tasks (p : Checked) (names : List String) : Task → Task → Prop where
  | active (here : Activations p names one two) : Tasks p names (.active one) (.active two)
  | fault : Tasks p names (.returned (.fault msg) held banks) (.returned (.fault msg') held banks)
  | ret : Tasks p names (.returned (.returned ok slots) held banks) (.returned (.returned ok slots) held banks)
  | joining (parked : Activations p names one two)
      (workers : Joins p names one.frame.proc two.frame.proc s t)
      (left : Tasks p names l l') (right : Tasks p names r r') :
      Tasks p names (.joining one s cut l r) (.joining two t cut l' r')

def Results (R : α → β → Prop) : Result α → Result β → Prop
  | .ok a,.ok b => R a b
  | .error a,.error b => a = b
  | _,_ => False

theorem Results.bind {α β γ δ : Type} {x : Result α} {y : Result β}
    {R : α → β → Prop} {S : γ → δ → Prop} (h : Results R x y)
    (left : α → Result γ) (right : β → Result δ)
    (k : ∀ a b, R a b → Results S (left a) (right b)) :
    Results S (x >>= left) (y >>= right) := by
  cases x <;> cases y <;> first | exact k _ _ h | contradiction | exact h

abbrev Together (p : Checked) (names : List String) (states : σ → τ → Prop)
    (left : Task × σ) (right : Task × τ) :=
  Tasks p names left.1 right.1 ∧ states left.2 right.2

theorem Results.shared {α β γ : Type} {R : β → γ → Prop} {x : Result α}
    {left : α → Result β} {right : α → Result γ} (agree : ∀ v, Results R (left v) (right v)) :
    Results R (x >>= left) (x >>= right) := by
  cases x with
  | ok v => exact agree v
  | error e => rfl

abbrev Advance (p : Checked) (names : List String) (states : σ → τ → Prop) :=
  Results (Together p names states)

theorem Activations.slots (s : Activations p names x y) : x.frame.slots = y.frame.slots := by
  cases s
  rfl

theorem Activations.banks (s : Activations p names x y) : x.banks = y.banks := by
  cases s
  rfl

theorem Activations.restart (parked : Activations p names one two)
    (site : Site p names one.frame.proc two.frame.proc i j)
    (slots : Slots) (held : Standard.Local) (banks : Array System.Row) :
    Activations p names {one with frame := {one.frame with pc := i,slots}, held,banks}
      {two with frame := {two.frame with pc := j,slots}, held,banks} := by
  cases parked with
  | at_ _ stack => exact .at_ site stack

theorem Site.start (pair : Site p names a b 0 0) (args : Slots) (held : Standard.Local)
    (banks : Array System.Row) :
    Tasks p names (.active {frame := Machine.frame a args,held,banks})
      (.active {frame := Machine.frame b args,held,banks}) := by
  unfold Machine.frame
  rw [Link.entrySlots_eq pair.body.header.1]
  exact .active (.at_ pair .nil)

theorem Results.same {α β γ : Type} {R : β → γ → Prop} {x y : Result α}
    {left : α → Result β} {right : α → Result γ} (h : x = y)
    (agree : ∀ v, Results R (left v) (right v)) : Results R (x >>= left) (y >>= right) := by
  subst y
  exact Results.shared agree

end Vive.Compiler.Correspondence.Scheduling
