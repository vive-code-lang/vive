-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Domain

/-! Simultaneous propagation over a finite-height domain. A layer is
    the least extension meeting every outgoing edge of the prior layer.
    The implementation revisits only sites whose input changed. -/

namespace Vive.Analysis.Propagation

inductive Decision (ε : Type) {β : Type} (yes : β → Prop) (no : Prop := ∀ x, ¬yes x) : Type where
  | found (x : β) (witness : yes x)
  | failed (why : ε) (refutation : no)

abbrev Table (α : Type) := Array (Option α)
abbrev Demand (α : Type) := Nat × α

/-- Local reasoning for each instruction and a complete list of its
    possible outgoing edges. The domain includes the unreached state. -/
structure Rules (α ι ε : Type) where
  domain : Domain (Option α)
  initial : α
  edge : Nat → α → ι → Nat → α → Prop
  demands : Nat → α → ι → List (Demand α)
  demands_iff : ∀ pc x ins k y, (k,y) ∈ demands pc x ins ↔ edge pc x ins k y
  conflict : Nat → ε
  missing : Nat → ε

variable {α ι ε : Type} {g : Rules α ι ε} {code : Array ι}

def tables (g : Rules α ι ε) : Domain (Table α) := Domain.arrays fun _ => g.domain

def Includes (g : Rules α ι ε) (a : Table α) (e : Demand α) : Prop :=
  ∃ t, a[e.1]? = some t ∧ g.domain.le (some e.2) t

theorem at_index {i : Nat} (h : (tables g).le a b) (here : a[i]? = some x) :
    ∃ y, b[i]? = some y ∧ g.domain.le x y := by
  obtain ⟨size,all⟩ := (Domain.arrays_iff _).mp h
  have hi : i < b.size := by rw [← size]; exact (Array.getElem?_eq_some_iff.mp here).1
  exact ⟨_,getElem?_pos b i hi,all i _ _ here (getElem?_pos b i hi)⟩

theorem includes_weaken (h : (tables g).le a b) (here : Includes g a e) : Includes g b e := by
  obtain ⟨x,hx,le⟩ := here
  obtain ⟨y,hy,xy⟩ := at_index h hx
  exact ⟨y,hy,g.domain.trans le xy⟩

def Edges (g : Rules α ι ε) (code : Array ι) (a : Table α) (pc : Nat) (b : Table α) : Prop :=
  ∀ s ins, a[pc]? = some (some s) → code[pc]? = some ins →
    ∀ k t, g.edge pc s ins k t → Includes g b (k,t)

def ClosedInto (g : Rules α ι ε) (code : Array ι) (a b : Table α) : Prop := ∀ pc, Edges g code a pc b

/-- The least extension satisfying every outgoing edge of the current layer. -/
structure Layer (g : Rules α ι ε) (code : Array ι) (a b : Table α) : Prop where
  includes : (tables g).le a b
  edges : ClosedInto g code a b
  least : ∀ c, (tables g).le a c → ClosedInto g code a c → (tables g).le b c

inductive Saturates (g : Rules α ι ε) (code : Array ι) : Table α → Table α → Prop where
  | stable : ClosedInto g code a a → Saturates g code a a
  | grow : Layer g code a b → a ≠ b → Saturates g code b c → Saturates g code a c

theorem Saturates.closed (h : Saturates g code a b) : (tables g).le a b ∧ ClosedInto g code b b := by
  induction h with
  | stable ok => exact ⟨(tables g).refl _,ok⟩
  | grow l _ _ ih => exact ⟨(tables g).trans l.includes ih.1,ih.2⟩

private theorem Layer.unique (h : Layer g code a b) (k : Layer g code a c) : b = c :=
  (tables g).antisymm (h.least _ k.includes k.edges) (k.least _ h.includes h.edges)

private theorem Layer.stable (h : Layer g code a b) (k : ClosedInto g code a a) : a = b :=
  (tables g).antisymm h.includes (h.least _ ((tables g).refl a) k)

theorem Saturates.unique (h : Saturates g code a b) (k : Saturates g code a c) : b = c := by
  induction h generalizing c with
  | stable ok =>
    cases k with
    | stable => rfl
    | grow l ne _ => exact (ne (l.stable ok)).elim
  | grow l ne _ ih =>
    cases k with
    | stable ok => exact (ne (l.stable ok)).elim
    | grow m _ rest => cases l.unique m; exact ih rest

def issue (g : Rules α ι ε) (code : Array ι) (a : Table α) (pc : Nat) : List (Demand α) :=
  match a[pc]?,code[pc]? with
  | some (some s), some ins => g.demands pc s ins
  | _, _ => []

private theorem issue_iff : (∀ e ∈ issue g code a pc, Includes g b e) ↔ Edges g code a pc b := by
  unfold Edges issue
  cases a[pc]? with
  | none => simp
  | some x => cases x <;> cases code[pc]? <;> simp [g.demands_iff,Prod.forall]

structure Work (α : Type) where
  table : Table α
  changed : List Nat := []

def Covers (g : Rules α ι ε) (a : Table α) (es : List (Demand α)) (b : Table α) : Prop :=
  (tables g).le a b ∧ ∀ e ∈ es, Includes g b e

/-- Every scheduled occurrence records a strict update of that cell.
    The indices are in reverse chronological order, as in `collect`. -/
inductive Revisions (g : Rules α ι ε) : Table α → List Nat → Table α → Prop where
  | empty : Revisions g a [] a
  | put (prior : Revisions g a changed b) (i : Nat) (hi : i < b.size)
      (grow : g.domain.le b[i] v) (diff : b[i] ≠ v) :
      Revisions g a (i :: changed) (b.set i v)

private theorem Revisions.append (h : Revisions g a xs b) (k : Revisions g b ys c) :
    Revisions g a (ys ++ xs) c := by
  induction k with
  | empty => exact h
  | put _ i hi grow diff ih => exact .put ih i hi grow diff

private theorem set_extends (b : Table α) (i : Nat) (hi : i < b.size) (grow : g.domain.le b[i] v) :
    (tables g).le b (b.set i v) := by
  refine (Domain.arrays_iff _).mpr ⟨by simp,?_⟩
  intro j x y hx hy
  by_cases h : i = j
  · subst j
    simp [hi] at hx hy
    simpa [hx,hy] using grow
  simp [h,hx] at hy
  subst y
  exact g.domain.refl _

private theorem Revisions.rank (h : Revisions g a xs b) :
    (tables g).rank b + xs.length ≤ (tables g).rank a := by
  induction h with
  | empty => simp
  | @put _ b v _ i hi grow diff ih =>
    have smaller := ((tables g).growth (set_extends b i hi grow)).resolve_left fun eq => by
      have same := congrArg (fun (t : Table α) => t[i]?) eq
      simp [hi,diff] at same
    simp only [List.length_cons]
    omega

private theorem Revisions.same (h : Revisions g a xs b) : ∀ i ∉ xs, a[i]? = b[i]? := by
  induction h with
  | empty => exact fun _ _ => rfl
  | put _ pc _ _ _ ih =>
    intro i missed
    simp only [List.mem_cons,not_or] at missed
    simpa [Ne.symm missed.1] using ih i missed.2

structure Batch (g : Rules α ι ε) (a : Table α) (es : List (Demand α)) (w : Work α) : Prop where
  covers : Covers g a es w.table
  least : ∀ b, Covers g a es b → (tables g).le w.table b
  revisions : Revisions g a w.changed w.table

theorem Batch.same (h : Batch g a es w) : ∀ i ∉ w.changed, a[i]? = w.table[i]? :=
  h.revisions.same

theorem Batch.charge (h : Batch g a es w) :
    (tables g).rank w.table + w.changed.length ≤ (tables g).rank a :=
  h.revisions.rank

theorem Batch.progress (h : Batch g a es w) (same : a = w.table) : w.changed = [] := by
  have cost := h.charge
  rw [same] at cost
  apply List.length_eq_zero_iff.mp
  omega

variable [DecidableEq α]

private def revise (g : Rules α ι ε) (a : Table α) (e : Demand α) :
    Decision ε (Batch g a [e]) (∀ b, ¬ Covers g a [e] b) :=
  let i := e.1
  if hi : i < a.size then
    match g.domain.merge a[i] (some e.2) with
    | .conflict bad =>
      .failed (g.conflict i) (by
        rintro b ⟨h,cs⟩
        obtain ⟨u,hit,inc⟩ := cs e (by simp)
        exact bad u (((Domain.arrays_iff _).mp h).2 i _ _ (getElem?_pos a i hi) hit) inc)
    | .ok next old incoming best =>
      if eq : a[i] = next then
        .found ⟨a,[]⟩ ⟨⟨(tables g).refl _,by
          simp only [List.forall_mem_singleton]
          exact ⟨_,getElem?_pos a i hi,eq ▸ incoming⟩⟩,fun _ h => h.1,.empty⟩
      else
        let b := a.set i next
        have here : b[i]? = some next := by simp [b]
        have other : ∀ j ≠ i, a[j]? = b[j]? := by intro j ne; simp [b,Ne.symm ne]
        .found ⟨b,[i]⟩ (by
          refine ⟨⟨set_extends a i hi old,?_⟩,?_,.put .empty i hi old eq⟩
          · simp only [List.forall_mem_singleton]; exact ⟨next,here,incoming⟩
          · rintro c ⟨le,cs⟩
            obtain ⟨size,atPC⟩ := (Domain.arrays_iff _).mp le
            refine (Domain.arrays_iff _).mpr ⟨by simpa [b] using size,?_⟩
            intro j x y hx hy
            by_cases h : j = i
            · subst j
              cases Option.some.inj (here.symm.trans hx)
              obtain ⟨z,hz,inc⟩ := cs e (by simp)
              cases Option.some.inj (hy.symm.trans hz)
              exact best _ (atPC i _ _ (getElem?_pos a i hi) hy) inc
            exact atPC j x y ((other _ h).trans hx) hy)
  else .failed (g.missing i) (by
    rintro b ⟨le,cs⟩
    obtain ⟨_,hit,_⟩ := cs e (by simp)
    exact hi (((Domain.arrays_iff _).mp le).1 ▸ (Array.getElem?_eq_some_iff.mp hit).1))

omit [DecidableEq α] in
private theorem Batch.then (first : Batch g a [e] w) (rest : Batch g w.table es t) :
    Batch g a (e :: es) ⟨t.table,t.changed ++ w.changed⟩ := by
  refine ⟨⟨(tables g).trans first.covers.1 rest.covers.1,?_⟩,?_,first.revisions.append rest.revisions⟩
  · simp only [List.forall_mem_cons]
    exact ⟨includes_weaken rest.covers.1 (first.covers.2 _ (by simp)),rest.covers.2⟩
  · intro c cs
    rw [Covers,List.forall_mem_cons] at cs
    exact rest.least c ⟨first.least c ⟨cs.1,by simpa using cs.2.1⟩,cs.2.2⟩

private def collect {answer : Work α → Prop} {failure : Prop} (g : Rules α ι ε) (a : Table α) (es : List (Demand α)) (changed : List Nat)
    (done : ∀ w, Batch g a es w → answer ⟨w.table,w.changed ++ changed⟩)
    (bad : (∀ b, ¬Covers g a es b) → failure) : Decision ε answer failure :=
  match es with
  | [] => .found ⟨a,changed⟩ (done ⟨a,[]⟩
      ⟨⟨(tables g).refl a,by simp⟩,fun _ h => h.1,.empty⟩)
  | e :: es =>
    match revise g a e with
    | .failed why no => .failed why (bad fun b h => no b ⟨h.1,by simpa using h.2 e (by simp)⟩)
    | .found w first =>
      collect g w.table es (w.changed ++ changed)
        (fun t rest => by simpa [List.append_assoc] using done _ (first.then rest))
        (fun no => bad fun b h =>
          no b ⟨first.least _ ⟨h.1,by simpa using h.2 e (by simp)⟩,fun i hi => h.2 i (.tail _ hi)⟩)

def scan (g : Rules α ι ε) (a : Table α) (es : List (Demand α)) :
    Decision ε (Batch g a es) (∀ b, ¬ Covers g a es b) :=
  collect g a es [] (by simp) id

/-- All unchanged predecessors already have their demands satisfied. -/
def Pending (g : Rules α ι ε) (code : Array ι) (a : Table α) (work : List Nat) : Prop :=
  ∀ pc ∉ work, Edges g code a pc a

omit [DecidableEq α] in
private theorem covers_layer (ready : Pending g code a work) :
    Covers g a (work.flatMap (issue g code a)) b ↔ (tables g).le a b ∧ ClosedInto g code a b := by
  constructor
  · rintro ⟨le,meets⟩
    refine ⟨le,fun pc => ?_⟩
    by_cases queued : pc ∈ work
    · exact issue_iff.mp fun e h => meets e (List.mem_flatMap.mpr ⟨pc,queued,h⟩)
    exact fun s ins cell op k t edge => includes_weaken le (ready pc queued s ins cell op k t edge)
  · rintro ⟨le,all⟩
    refine ⟨le,fun e he => ?_⟩
    obtain ⟨pc,_,hit⟩ := List.mem_flatMap.mp he
    exact issue_iff.mpr (all pc) e hit

private theorem layer_exists (le : (tables g).le a c) (edges : ClosedInto g code a c) :
    ∃ b, Layer g code a b := by
  have ready : Pending g code a (List.range code.size) := by
    intro pc missing s ins _ fetched
    exact (missing (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetched).1)).elim
  cases scan g a ((List.range code.size).flatMap (issue g code a)) with
  | failed _ no => exact (no c ((covers_layer ready).mpr ⟨le,edges⟩)).elim
  | found w batch =>
    obtain ⟨prior,next⟩ := (covers_layer ready).mp batch.covers
    exact ⟨_,prior,next,fun t h k => batch.least t ((covers_layer ready).mpr ⟨h,k⟩)⟩

/-- A table that covers all successor constraints of its refinements
    bounds the least extensions, including at every back edge. -/
theorem within (le : (tables g).le a c) (safe : ∀ b, (tables g).le b c → ClosedInto g code b c) :
    ∃ b, Saturates g code a b ∧ (tables g).le b c := by
  obtain ⟨b,l⟩ := layer_exists le (safe _ le)
  by_cases eq : a = b
  · subst b; exact ⟨a,.stable l.edges,le⟩
  obtain ⟨endPC,path,bound⟩ := within (l.least _ le (safe _ le)) safe
  exact ⟨endPC,.grow l eq path,bound⟩
termination_by (tables g).rank a
decreasing_by exact ((tables g).growth l.includes).resolve_left eq

omit [DecidableEq α] in
private theorem Layer.proceeds (l : Layer g code a b) (diff : a ≠ b) :
    Saturates g code a t ↔ Saturates g code b t := by
  refine ⟨fun path => ?_,.grow l diff⟩
  cases path with
  | stable closed => exact (diff (l.stable closed)).elim
  | grow m _ tail => cases l.unique m; exact tail

def solve (g : Rules α ι ε) (code : Array ι) (a : Table α) (work : List Nat)
    (ready : Pending g code a work) (rest : ∀ t, goal t ↔ Saturates g code a t) : Decision ε goal :=
  match scan g a (work.flatMap (issue g code a)) with
  | .failed why no => .failed why (by
    intro b possible
    cases (rest _).mp possible with
    | stable closed => exact no _ ((covers_layer ready).mpr ⟨(tables g).refl a,closed⟩)
    | grow l _ _ => exact no _ ((covers_layer ready).mpr ⟨l.includes,l.edges⟩))
  | .found w batch =>
    have l : Layer g code a w.table :=
      let proof := (covers_layer ready).mp batch.covers
      ⟨proof.1,proof.2,fun c le edges => batch.least c ((covers_layer ready).mpr ⟨le,edges⟩)⟩
    have next : Pending g code w.table w.changed := fun pc missed s ins cell op =>
      l.edges pc s ins ((batch.same pc missed).trans cell) op
    if done : w.changed = [] then
      .found w.table (by
        apply (rest _).mpr
        have closed : ClosedInto g code w.table w.table := fun pc => next pc (by simp [done])
        by_cases eq : a = w.table
        · rw [eq]; exact .stable closed
        exact .grow l eq (.stable closed))
    else
      have diff : a ≠ w.table := fun eq => done (batch.progress eq)
      solve g code w.table w.changed next fun t => (rest t).trans (l.proceeds diff)
termination_by (tables g).rank a
decreasing_by exact ((tables g).growth l.includes).resolve_left diff

def start (g : Rules α ι ε) (code : Array ι) : Table α :=
  (Array.replicate code.size none).setIfInBounds 0 (some g.initial)

/-- An implicit annotation consists of the least successive closures of
    the actual entry until every possible continuation is accounted for. -/
def Inferred (g : Rules α ι ε) (code : Array ι) : Table α → Prop := Saturates g code (start g code)

def infer (g : Rules α ι ε) (code : Array ι) : Decision ε (Inferred g code) :=
  solve g code (start g code) [0] (by
    intro pc other s _ hit
    simp only [List.mem_singleton] at other
    simp [start,Array.getElem?_setIfInBounds,Ne.symm other,Array.getElem?_replicate] at hit) (fun _ => Iff.rfl)

end Vive.Analysis.Propagation
