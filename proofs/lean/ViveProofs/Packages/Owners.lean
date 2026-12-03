-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Objects
import ViveProofs.Packages.Propagation

/-! Ownership of native object bodies. Calls inside generated helpers count
    toward the containing worker. Shared helpers carry their sharing
    requirement further across the graph until a materialized worker. -/
namespace ViveProofs.Packages.Owners
open Vive.Core Vive.Compiler.Package
open ViveProofs.Packages.Propagation

variable {nodes : Std.HashSet String} {children : String → List String}

/-- An additional caller can turn a unique owner into a shared one. -/
def Below (a b : WorkerOwner) := a = .missing ∨ a = b ∨ b = .shared

private theorem Below.antisymm (h : Below a b) (k : Below b a) : a = b := by
  rcases h with rfl | rfl | rfl <;> simp_all [Below,eq_comm]

private theorem progress {old offer next : WorkerOwner}
    (added : old.extend offer = some next) :
    Below old next ∧ Below offer next ∧
    (∀ y, Below old y → Below offer y → Below next y) := by
  cases old <;> cases offer <;> simp [WorkerOwner.extend] at added <;> simp_all [Below]
  rintro y (rfl|rfl) (h|h) <;> simp_all

private def domain (nodes : Std.HashSet String) (children : String → List String) :
    Domain (placement nodes children) where
  le := Below
  refl _ := .inr (.inl rfl)
  trans := by
    intro x y z h k
    rcases h with rfl | rfl | rfl <;> simp_all [Below,eq_comm]
  accept := WorkerOwner.receive
  mono := by
    intro n x y h
    rcases h with rfl | rfl | rfl <;> simp [Below,WorkerOwner.receive]
  unchanged := by
    intro n x offer h
    change x.extend (offer.receive n) = none at h
    generalize offer.receive n = incoming at *
    cases x <;> cases incoming <;> simp_all [WorkerOwner.extend, Below]
  grows h := (progress h).1
  receives h := (progress h).2.1
  least h := (progress h).2.2 _

private def rank : WorkerOwner → Nat
  | .missing => 2
  | .one _ => 1
  | .shared => 0

private def bound (nodes : Std.HashSet String) (children : String → List String)
    (names : List String) (targets : ∀ n t, t ∈ children n → t ∈ names) :
    (domain nodes children).Bound where
  limit _ := .shared
  closed _ _ _ := .inr (.inr rfl)
  names := names
  targets := targets
  rank _ := rank
  decrease := by
    intro n x offer y h _
    change x.extend (offer.receive n) = some y at h
    generalize offer.receive n = incoming at *
    cases x <;> cases incoming <;> cases y <;> simp_all [WorkerOwner.extend, rank]

variable {workers : List String}

/-- A materialized worker reaches a callee through zero or more generated
    helpers. The recursive path back to the same owner introduces no owner. -/
inductive Caller (workers : List String) (children : String → List String) (owner : String) :
    String → Prop where
  | direct (source : owner ∈ workers) (called : n ∈ children owner) (different : owner ≠ n) :
      Caller workers children owner n
  | helper (prior : Caller workers children owner helper) (generated : helper ∉ workers)
      (called : n ∈ children helper) (different : owner ≠ n) : Caller workers children owner n

/-- Two distinct owners require a linkable callee. A shared generated helper
    passes that requirement to each callee, including a recursive one. -/
inductive Shared (workers : List String) (children : String → List String) : String → Prop where
  | conflict (a : Caller workers children x n) (b : Caller workers children y n) (different : x ≠ y) :
      Shared workers children n
  | helper (prior : Shared workers children helper) (generated : helper ∉ workers)
      (called : n ∈ children helper) : Shared workers children n

theorem Caller.materialized (entry : Caller workers children x n) : x ∈ workers := by
  induction entry <;> assumption

/-- Shared generated helpers have at least two different owners. At a
    materialized callee one of those owners might be the callee itself. -/
private theorem Shared.other (link : Shared workers children n) (skip : String)
    (allowed : skip = n ∨ n ∉ workers) : ∃ x, x ≠ skip ∧ Caller workers children x n := by
  induction link with
  | @conflict x n y a b ne =>
    by_cases same : x = skip
    · subst x; exact ⟨y,Ne.symm ne,b⟩
    · exact ⟨x,same,a⟩
  | helper _ generated call ih =>
    obtain ⟨x,diff,prior⟩ := ih (.inr generated)
    refine ⟨x,diff,.helper prior generated call ?_⟩
    rcases allowed with rfl | local_
    · exact diff
    · exact fun eq => local_ (eq ▸ prior.materialized)

theorem Shared.caller (link : Shared workers children n) : ∃ x, Caller workers children x n := by
  obtain ⟨x,_,owner⟩ := link.other n (.inl rfl)
  exact ⟨x,owner⟩

/-- Which workers own this symbol, independently of the placement worklist. -/
def Owns (workers : List String) (children : String → List String) (n : String) : WorkerOwner → Prop
  | .missing => ¬ Shared workers children n ∧ ¬ ∃ x, Caller workers children x n
  | .one owner => ¬ Shared workers children n ∧ Caller workers children owner n
  | .shared => Shared workers children n

private theorem Caller.same (a : Caller workers children x n) (b : Caller workers children y n)
    (single : ¬ Shared workers children n) : x = y :=
  Classical.byContradiction fun ne => single (.conflict a b ne)

private theorem Owns.unique (a : Owns workers children n v) (b : Owns workers children n w) : v = w := by
  cases v <;> cases w <;> simp_all [Owns]
  exact a.2.same b a.1

private noncomputable def expected (workers : List String) (children : String → List String) (n : String) :
    WorkerOwner := by
  classical
  exact if Shared workers children n then .shared
    else if h : ∃ x, Caller workers children x n then .one (Classical.choose h)
    else .missing

private theorem expected_owns : Owns workers children n (expected workers children n) := by
  unfold expected
  split
  · assumption
  split
  · rename_i h
    exact ⟨by assumption,Classical.choose_spec h⟩
  · exact ⟨by assumption,by assumption⟩

private theorem Caller.expected (c : Caller workers children x n) : Below (.one x) (expected workers children n) := by
  have owns := expected_owns (workers := workers) (children := children) (n := n)
  cases h : Owners.expected workers children n <;> simp [h,Owns] at owns
  · exact (owns.2 x c).elim
  · exact .inr (.inl (congrArg WorkerOwner.one (c.same owns.2 owns.1)))
  · exact .inr (.inr rfl)

private theorem Shared.expected (c : Shared workers children n) : expected workers children n = .shared := by
  simp [Owners.expected,c]

private structure Closed (workers : List String) (children : String → List String)
    (owner : String → WorkerOwner) : Prop where
  direct : ∀ w ∈ workers, ∀ n ∈ children w, w ≠ n → Below (.one w) (owner n)
  helper : ∀ h ∉ workers, ∀ n ∈ children h, owner h ≠ .one n → Below (owner h) (owner n)

private theorem closed_iff :
    (domain (.ofList workers) children).Closed v ↔ Closed workers children v := by
  simp only [Domain.Closed, Domain.Edges,domain,placement,Propagation.offered,WorkerOwner.receive,
    Std.HashSet.contains_ofList, List.contains_iff_mem, beq_iff_eq]
  constructor
  · intro h
    constructor
    · intro w source n call ne
      simpa [source,ne] using h w n call
    · intro x helper n call ne
      simpa [helper,ne] using h x n call
  · intro h src n target
    by_cases source : src ∈ workers
    · by_cases same : src = n
      · subst n; simp [source,Below]
      · simpa [source,same] using h.direct src source n target same
    · by_cases same : v src = .one n
      · simp [source,same,Below]
      · simpa [source,same] using h.helper src source n target same

private theorem expected_closed : Closed workers children (expected workers children) := by
  constructor
  · exact fun w src n call ne => Caller.expected (.direct src call ne)
  · intro h helper n call ne
    have owns := expected_owns (workers := workers) (children := children) (n := h)
    cases prev : expected workers children h
    · exact .inl rfl
    · rw [prev] at owns ne
      exact Caller.expected (.helper owns.2 helper call (by simpa using ne))
    · rw [prev] at owns
      exact .inr (.inr (Shared.expected (.helper owns helper call)))

private theorem Caller.covered (call : Caller workers children x n) (h : Closed workers children v) :
    Below (.one x) (v n) := by
  induction call with
  | direct source site ne => exact h.direct _ source _ site ne
  | helper _ generated site ne ih =>
    rcases ih with missing | same | shared
    · cases missing
    · rw [same]
      exact h.helper _ generated _ site (by simpa [←same] using ne)
    · have more := h.helper _ generated _ site (by simp [shared])
      rw [shared] at more
      exact .inr (.inr (by simpa [Below,eq_comm] using more))

private theorem Shared.covered (call : Shared workers children n) (h : Closed workers children v) :
    v n = .shared := by
  induction call with
  | conflict a b ne =>
    rcases a.covered h with missing | same | shared
    · cases missing
    · rcases b.covered h with missing | same' | shared
      · cases missing
      · exact (ne (WorkerOwner.one.inj (same.trans same'.symm))).elim
      · exact shared
    · exact shared
  | helper _ generated site ih =>
    have more := h.helper _ generated _ site (by simp [ih])
    simpa [Below,ih,eq_comm] using more

private theorem expected_le (h : Closed workers children v) : Below (expected workers children n) (v n) := by
  have owns := expected_owns (workers := workers) (children := children) (n := n)
  cases got : expected workers children n
  · exact .inl rfl
  · rw [got] at owns
    exact owns.2.covered h
  · rw [got] at owns
    exact .inr (.inr (Shared.covered owns h))

private theorem labels (workers : List String) (children : String → List String)
    (names : List String) (targets : ∀ n t, t ∈ children n → t ∈ names) :
    ((placement (.ofList workers) children).solve {} workers).getD n .missing = expected workers children n := by
  let d := domain (.ofList workers) children
  have below (v : String → WorkerOwner) : d.Below ((placement (.ofList workers) children).read {}) v := by
    intro name
    exact .inl (by simp [Propagation.read,placement])
  have ready : d.Ready {} workers := by
    intro src absent n _
    simp [d,domain,placement,Propagation.offered,Propagation.read,WorkerOwner.receive,
      Std.HashSet.contains_ofList,absent, Below]
  have answer := Domain.solve (bound (.ofList workers) children names targets) {} workers (below _) ready
  exact Below.antisymm (answer.least _ (below _) (closed_iff.mpr expected_closed) n)
    (expected_le (closed_iff.mp answer.closed))

/-- Exact characterization of the planner's helper-owner table.
    Recursion and repeated calls from one owner keep the unique label.
    The only source of sharing is two distinct owners meeting, possibly
    through another shared helper. -/
theorem workerOwners_iff (ws : List String) (byName : Std.HashMap String CheckedProc)
    (deps : CheckedProc → List String) :
    (workerOwners byName ws (.ofList ws) deps).getD n .missing = owner ↔
      Owns ws (fun s => deps byName[s]!) n owner := by
  let children := fun (n : String) => deps byName[n]!
  let names := deps default ++ byName.toList.flatMap (fun k => deps k.2)
  have targets (m t) (call : t ∈ children m) : t ∈ names := by
    simp only [children,Std.HashMap.getElem!_eq_get!_getElem?] at call
    cases src : byName[m]?
    · exact List.mem_append_left _ (by simpa [src] using call)
    · rename_i q
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(m,q),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr src,by simpa [src] using call⟩)
  rw [workerOwners, labels ws children names targets]
  exact ⟨fun eq => eq ▸ expected_owns,Owns.unique expected_owns⟩

theorem claimed_iff (ws : List String) (byName : Std.HashMap String CheckedProc)
    (deps : CheckedProc → List String) :
    (∃ caller, Caller ws (fun s => deps byName[s]!) caller n) ↔
      (workerOwners byName ws (.ofList ws) deps).getD n .missing ≠ .missing := by
  rw [ne_eq,workerOwners_iff,Owns]
  constructor
  · exact fun h no => no.2 h
  · exact fun h => Classical.byContradiction fun missing => h ⟨fun shared => missing shared.caller,missing⟩

theorem shared_iff (ws : List String) (byName : Std.HashMap String CheckedProc)
    (deps : CheckedProc → List String) :
    Shared ws (fun s => deps byName[s]!) n ↔
      (workerOwners byName ws (.ofList ws) deps).getD n .missing = .shared :=
  (workerOwners_iff (n := n) (owner := .shared) ws byName deps).symm

private structure Matches (ws : List String) (cs : String → List String)
    (others : List String) (next : String → List String) : Prop where
  worker : ∀ n, n ∈ ws ↔ n ∈ others
  call : ∀ n t, t ∈ cs n ↔ t ∈ next n

private theorem Matches.symm (h : Matches ws cs others next) : Matches others next ws cs :=
  ⟨fun x => (h.worker x).symm, fun x y => (h.call x y).symm⟩

private theorem Matches.caller (h : Matches ws cs others next) (called : Caller ws cs x n) :
    Caller others next x n := by
  induction called with
  | direct src edge ne => exact .direct ((h.worker _).mp src) ((h.call _ _).mp edge) ne
  | helper _ src edge ne ih =>
    exact .helper ih (fun bad => src ((h.worker _).mpr bad)) ((h.call _ _).mp edge) ne

private theorem Matches.shared (h : Matches ws cs others next) (shared : Shared ws cs n) :
    Shared others next n := by
  induction shared with
  | conflict a b ne => exact .conflict (h.caller a) (h.caller b) ne
  | helper _ src edge ih => exact .helper ih (fun bad => src ((h.worker _).mpr bad)) ((h.call _ _).mp edge)

private theorem Matches.owns (h : Matches ws cs others next) (owner : Owns ws cs n o) :
    Owns others next n o := by
  cases o with
  | shared => exact h.shared owner
  | one _ => exact ⟨fun s => owner.1 (h.symm.shared s),h.caller owner.2⟩
  | missing =>
    exact ⟨fun s => owner.1 (h.symm.shared s),fun ⟨x,c⟩ => owner.2 ⟨x,h.symm.caller c⟩⟩

/-- Worker order, call order, and repeated edges have no effect on the
    inferred ownership of each symbol. -/
theorem workerOwners_congr {ws other : List String}
    {a b : Std.HashMap String CheckedProc} {f g : CheckedProc → List String}
    (same : ∀ s, s ∈ ws ↔ s ∈ other)
    (calls : ∀ s t : String, t ∈ f a[s]! ↔ t ∈ g b[s]!) :
    (workerOwners a ws (.ofList ws) f).getD n .missing =
      (workerOwners b other (.ofList other) g).getD n .missing := by
  have h : Matches ws (fun s => f a[s]!) other (fun s => g b[s]!) := ⟨same,calls⟩
  exact (workerOwners_iff ws a f).mpr (h.symm.owns ((workerOwners_iff other b g).mp rfl))

end ViveProofs.Packages.Owners
