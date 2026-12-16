-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Observation
import Vive.Compiler.Correspondence.Alignment.Refusal
import Vive.Compiler.Correspondence.Scheduling.Plan
import Vive.Core.Reference.Scheduler.Execution

/-! Relate the two sides of a live scheduler tree. Frames remember
    paired PCs. Saved callers remember both ordinary exits, while a
    parent waiting on two children remembers all four continuations.
    The remaining state, including resources and bank identities, agrees. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World)
open Machine (Continuation)

section
variable {p q : Checked} {scope : Scope} {a b : CheckedProc} {i j : Nat}

theorem Header.locals (h : Header a b) : a.decl.locals.length = b.decl.locals.length := by
  simpa using congrArg Array.size h.1.2.2.2.2

theorem Header.capabilities (h : Header a b) : a.decl.capabilities = b.decl.capabilities :=
  h.1.2.2.2.1

theorem Header.type (h : Header a b) (n : Nat) :
    a.decl.slots[n]!.ty = b.decl.slots[n]!.ty := by
  have slot := congrArg (fun xs : List Link.Place => (xs[n]?).map (·.ty)) h.1.2.1
  simp only [Link.places_slots, List.getElem?_map] at slot
  rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD]
  cases left : a.decl.slots[n]? <;> cases right : b.decl.slots[n]? <;> simp_all

structure Site (p : Checked) (scope : Scope) (a b : CheckedProc) (i j : Nat) : Prop where
  header : Header a b
  controls : Simulation p scope a b i j

private theorem Rule.map {R T : Location} (h : Rule p ns a b i j R)
    (f : ∀ {x y}, R x y → T x y) : Rule p ns a b i j T := by
  cases h with
  | jump l r h => exact .jump l r (f h)
  | ret l r => exact .ret l r
  | fault l r priority => exact .fault l r priority
  | work l r op call y n => exact .work l r op call (f y) (fun reason => f (n reason))
  | fork l r u v workers no cases_ =>
    exact .fork l r u v workers (fun h => f (no h)) (fun x y => f (cases_ x y))

theorem Site.motion (s : Site p scope a b i j) :
    Motion p scope a b i j (Site p scope a b) := by
  obtain ⟨R,here,closed⟩ := s.controls
  have next {x y} (h : R x y) : Site p scope a b x y := ⟨s.header,R,h,closed⟩
  cases closed i j here with
  | same rule => exact .same (rule.map next)
  | left allowed jump finite other child => exact .left allowed jump finite other (next child)
  | right allowed jump finite other child => exact .right allowed jump finite other (next child)

theorem Site.rule (s : Site p ⟨ns,.clock,may⟩ a b i j) :
    Rule p ⟨ns,.clock,may⟩ a b i j (Site p ⟨ns,.clock,may⟩ a b) := by
  cases s.motion <;> first | assumption | contradiction

theorem Body.start (body : Body p scope a b) (local_ : a.decl.nativeLeaf = none) :
    Site p scope a b 0 0 := ⟨body.header,body.entered local_⟩

theorem Certificate.worker (c : Certificate p q root pace) (name : String)
    (here : name ∈ c.names) (local_ : localWorker p name) :
    ∃ a b, p.findProc? name = some a ∧ q.findProc? name = some b ∧ Site p c.scope a b 0 0 := by
  obtain ⟨a,b,l,r,body⟩ := c.lookup name here
  exact ⟨a,b,l,r,body.start (by simpa only [localWorker,l,Option.any_some,Option.isNone_iff_eq_none] using local_)⟩

theorem Certificate.root (c : Certificate p q name pace)
    (before : p.findProc? name = some a) (after : q.findProc? name = some b) :
    Site p c.scope a b 0 0 := by
  simpa only [before,after,Option.some.injEq,exists_and_left,exists_eq_left'] using
    c.worker name c.entry c.local_

end

/-- A suspended call can return on the refusal edge only if the
    current pair of callees both reach a refusal instruction. -/
def BothRefuse (a b : CheckedProc) :=
  ∃ i j : Nat, a.code[i]? = some (.ret false) ∧ b.code[j]? = some (.ret false)

theorem Certificate.returning (c : Certificate p q name pace)
    (left : p.findProc? n = some a) (right : q.findProc? n = some b)
    (returns : BothRefuse a b) : c.scope.refusal (.call n ts args ws) := by
  cases ws
  · change c.mayRefuse n = true
    obtain ⟨i,j,l,r⟩ := returns
    rw [c.refusals,fallible,Alignment.localRefusal left l,Alignment.localRefusal right r]
    rfl
  · rfl

theorem Certificate.external (c : Certificate p q name pace)
    (left : p.findProc? n = some a) (right : q.findProc? n = some b)
    (native : a.decl.nativeLeaf = some leaf) (linked : b.decl.nativeLeaf = some leaf) :
    c.scope.refusal (.call n ts args ws) := by
  cases ws
  · change c.mayRefuse n = true
    rw [c.refusals,fallible,Alignment.foreign left native,Alignment.foreign right linked]
    rfl
  · rfl

inductive Stack (p : Checked) (scope : Scope) :
    CheckedProc → CheckedProc → List Continuation → List Continuation → Prop where
  | nil : Stack p scope a b [] []
  | push (priority : a.priorityGroupsAt i = b.priorityGroupsAt j)
      (yes : Site p scope a b y y') (no : BothRefuse c d → Site p scope a b n n')
      (rest : Stack p scope a b ks ls) :
      Stack p scope c d
        (⟨⟨a,i,slots⟩,args,parents,y,n⟩::ks) (⟨⟨b,j,slots⟩,args,parents,y',n'⟩::ls)

inductive Activations (p : Checked) (scope : Scope) : Activation → Activation → Prop where
  | at_ (site : Site p scope a b i j) (saved : Stack p scope a b ks ls) :
      Activations p scope ⟨⟨a,i,s⟩,ks,held,banks,rest⟩ ⟨⟨b,j,s⟩,ls,held,banks,rest⟩

structure Joins (p : Checked) (scope : Scope) (a b : CheckedProc) (s t : Parallel.Site) : Prop where
  left : s.left = t.left
  right : s.right = t.right
  resume : ∀ u v, Site p scope a b (s.continuation u v) (t.continuation u v)

inductive Tasks (p : Checked) (scope : Scope) : Task → Task → Prop where
  | active (here : Activations p scope one two) : Tasks p scope (.active one) (.active two)
  | fault : Tasks p scope (.returned (.fault msg) held banks) (.returned (.fault msg') held banks)
  | ret : Tasks p scope (.returned (.returned ok slots) held banks) (.returned (.returned ok slots) held banks)
  | joining (parked : Activations p scope one two)
      (workers : Joins p scope one.frame.proc two.frame.proc s t)
      (left : Tasks p scope l l') (right : Tasks p scope r r') :
      Tasks p scope (.joining one s cut l r) (.joining two t cut l' r')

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

theorem Results.map {α β γ δ : Type} {A : α → β → Prop} {B : γ → δ → Prop}
    {x : Result α} {y : Result β} {f : α → γ} {g : β → δ} (agree : Results A x y)
    (keep : ∀ a b, A a b → B (f a) (g b)) : Results B (x.map f) (y.map g) := by
  cases x <;> cases y <;> first | exact keep _ _ agree | contradiction | exact agree

abbrev Together (p : Checked) (scope : Scope) (states : σ → τ → Prop)
    (left : Task × σ) (right : Task × τ) :=
  Tasks p scope left.1 right.1 ∧ states left.2 right.2

theorem Results.shared {α β γ : Type} {R : β → γ → Prop} {x : Result α}
    {left : α → Result β} {right : α → Result γ} (agree : ∀ v, Results R (left v) (right v)) :
    Results R (x >>= left) (x >>= right) := by
  cases x with
  | ok v => exact agree v
  | error e => rfl

abbrev Advance (p : Checked) (scope : Scope) (states : σ → τ → Prop) :=
  Results (Together p scope states)

theorem Activations.slots (s : Activations p scope x y) : x.frame.slots = y.frame.slots := by
  cases s
  rfl

theorem Activations.banks (s : Activations p scope x y) : x.banks = y.banks := by
  cases s
  rfl

theorem Activations.restart (parked : Activations p scope one two)
    (site : Site p scope one.frame.proc two.frame.proc i j)
    (slots : Slots) (held : Standard.Local) (banks : Array System.Row) :
    Activations p scope {one with frame := {one.frame with pc := i,slots}, held,banks}
      {two with frame := {two.frame with pc := j,slots}, held,banks} := by
  cases parked with
  | at_ _ stack => exact .at_ site stack

theorem Site.start (pair : Site p scope a b 0 0) (args : Slots) (held : Standard.Local)
    (banks : Array System.Row) :
    Tasks p scope (.active {frame := Machine.frame a args,held,banks})
      (.active {frame := Machine.frame b args,held,banks}) := by
  unfold Machine.frame
  rw [Link.entrySlots_eq pair.header.1]
  exact .active (.at_ pair .nil)

theorem Results.same {α β γ : Type} {R : β → γ → Prop} {x y : Result α}
    {left : α → Result β} {right : α → Result γ} (h : x = y)
    (agree : ∀ v, Results R (left v) (right v)) : Results R (x >>= left) (y >>= right) := by
  subst y
  exact Results.shared agree

end Vive.Compiler.Correspondence.Scheduling
