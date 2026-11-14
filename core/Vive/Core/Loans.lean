import Std
import Vive.Core.IR.LoanOrigin

namespace Vive.Core

/-- A local read loan retains its immediate source until the local is dropped.
    Incoming borrowed parameters are live for the entire call. -/
inductive SlotState where
  | vacant | live | maybeScalar
  | partitioned (roots : List Nat) (resource : Bool)
  | child (owner first : Nat)
  | loan (origin : LoanOrigin Nat (Option Nat))
  deriving DecidableEq, Inhabited

@[match_pattern] abbrev SlotState.borrowed (parent : Nat) (field : Option Nat := none) : SlotState :=
  .loan (.exact parent field)
@[match_pattern] abbrev SlotState.alternatives (first second : Nat) (rest : List Nat) : SlotState :=
  .loan (.alternatives first second rest)
@[match_pattern] abbrev SlotState.paired (left right : Nat) : SlotState := .loan (.product left right)

def SlotState.origin? : SlotState → Option Nat
  | .borrowed origin _ => some origin
  | _ => none

def SlotState.retains (state : SlotState) (origin : Nat) : Bool :=
  match state with
  | .loan roots => roots.contains origin
  | .child owner _ => origin == owner
  | .partitioned roots _ => roots.contains origin
  | _ => false

def SlotState.hasLoan (slots : Array SlotState) (origin : Nat) : Bool :=
  slots.any (·.retains origin)

def SlotState.fromOrigins (first : Nat) (others : List Nat) (field : Option Nat := none) : SlotState :=
  .loan (.choices first others field)

private def SlotState.isRead : SlotState → Bool
  | .borrowed .. | .child .. | .alternatives .. => true
  | _ => false

/-- Both incoming states must be live read loans. Slot order gives their
    union a canonical representation independent of predecessor order. -/
def SlotState.joinReads? (left right : SlotState) (size : Nat) : Option SlotState :=
  if left.isRead && right.isRead then
    match (List.range size).filter (fun i => left.retains i || right.retains i) with
    | [] => none
    | first :: rest => some (fromOrigins first rest)
  else none

private theorem SlotState.fromOrigins_retains (first : Nat) (rest : List Nat) :
    (fromOrigins first rest).retains i = true ↔ i ∈ first :: rest := by
  cases rest <;> simp [fromOrigins, LoanOrigin.choices, retains, or_assoc]

/-- At a merge, exactly the live immediate parents from both predecessor
    states remain protected. The slot table bounds every valid parent index. -/
theorem SlotState.joinReads_retains (merged : joinReads? left right size = some joined)
    (valid : i < size) : joined.retains i = true ↔ left.retains i = true ∨ right.retains i = true := by
  unfold joinReads? at merged
  split at merged
  · generalize members : (List.range size).filter (fun i => left.retains i || right.retains i) = parents at merged
    cases parents with
    | nil => simp at merged
    | cons first rest =>
      have eq : fromOrigins first rest = joined := Option.some.inj merged
      rw [← eq, fromOrigins_retains, ← members]
      simp [valid]
  · contradiction

/-- A source can have several simultaneous readers, and each reader can
    project a field, a word subspan, or another read loan. -/
inductive BorrowPath (slots : Array SlotState) : Nat → Nat → Prop
  | direct (edge : slots[child]? = some (.borrowed parent field)) : BorrowPath slots parent child
  | extend (path : BorrowPath slots root parent) (edge : slots[child]? = some (.borrowed parent field)) :
      BorrowPath slots root child

/-- Checking only immediate children suffices at a mutation, move or drop:
    a live descendant keeps the root protected at every nesting depth. -/
theorem BorrowPath.protects_root (path : BorrowPath slots root child) :
    SlotState.hasLoan slots root = true := by
  induction path with
  | direct edge =>
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_of_getElem? edge, by simp [SlotState.retains]⟩
  | extend _ _ ih => exact ih

/-- Follow at most one edge per live slot. A result borrowed from a caller
    must be derived from the input named in the procedure declaration. -/
def BorrowPath.reaches (slots : Array SlotState) (root source : Nat) : Nat → Bool
  | 0 => root == source
  | fuel + 1 =>
    if root = source then true
    else match slots[source]? with
      | some (.borrowed parent _) => reaches slots root parent fuel
      | _ => false

theorem BorrowPath.reaches_sound {slots : Array SlotState} {root source fuel : Nat}
    (h : reaches slots root source fuel = true) : root = source ∨ BorrowPath slots root source := by
  induction fuel generalizing source with
  | zero => exact Or.inl (by simpa [reaches] using h)
  | succ fuel ih =>
    by_cases same : root = source
    · exact Or.inl same
    · cases edge : slots[source]? with
      | none => simp [reaches, same, edge] at h
      | some state =>
        cases state with
        | vacant | live | maybeScalar | child _ _ | partitioned _ _ => simp [reaches, same, edge] at h
        | loan origin => cases origin with
          | alternatives _ _ _ | product _ _ => simp [reaches, same, edge] at h
          | exact parent field =>
            have prev := ih (source := parent) (by simpa [reaches, same, edge] using h)
            rcases prev with rfl | path
            · exact Or.inr (.direct edge)
            · exact Or.inr (path.extend edge)

/-- Every possible immediate parent of a shared result stays protected while
    the result is live. A projection of that result also retains the result. -/
theorem SlotState.alternatives_protect {slots : Array SlotState} {child : Nat}
    (held : slots[child]? = some (.alternatives first second more))
    (parent : origin ∈ first :: second :: more) : hasLoan slots origin = true := by
  apply Array.any_eq_true'.mpr
  refine ⟨_, Array.mem_of_getElem? held, ?_⟩
  simpa [SlotState.retains, List.mem_cons, or_assoc] using parent

/-- A value belongs to named roots only if every one of its possible origins
    can be derived from those roots. -/
inductive CoveredBy (slots : Array SlotState) (roots : List Nat) : Nat → Prop
  | named (mem : n ∈ roots) : CoveredBy slots roots n
  | projection (atSlot : slots[n]? = some (.borrowed parent field))
      (covered : CoveredBy slots roots parent) : CoveredBy slots roots n
  | choices (atSlot : slots[n]? = some (.alternatives first second rest))
      (covered : ∀ p ∈ first :: second :: rest, CoveredBy slots roots p) : CoveredBy slots roots n

namespace CoveredBy

private def parentsReady (known : List Nat) : SlotState → Bool
  | .borrowed parent _ => known.contains parent
  | .alternatives first second rest => (first :: second :: rest).all known.contains
  | _ => false

/-- Saturate at most once per slot. A cycle with no named root cannot prove
    itself, and shared subgraphs cost polynomial time even on a refusal. -/
private def grow (slots : Array SlotState) (known : List Nat) : List Nat :=
  (List.range slots.size).filter fun i => known.contains i || (slots[i]?).any (parentsReady known)

private theorem grow_sound (valid : ∀ p ∈ known, CoveredBy slots roots p)
    (member : p ∈ grow slots known) : CoveredBy slots roots p := by
  have step := (List.mem_filter.mp member).2
  have test : known.contains p = true ∨ (slots[p]?).any (parentsReady known) = true := by
    simpa [Bool.or_eq_true] using step
  rcases test with old | added
  · exact valid _ (by simpa using old)
  · cases atSlot : slots[p]? with
    | none => simp [atSlot] at added
    | some state =>
      cases state with
      | vacant | live | maybeScalar | child _ _ | partitioned _ _ => simp [atSlot, parentsReady] at added
      | loan origin => cases origin with
        | product _ _ => simp [atSlot, parentsReady] at added
        | exact parent field =>
          exact .projection atSlot (valid _ (by simpa [atSlot, parentsReady] using added))
        | alternatives first second rest =>
          apply CoveredBy.choices atSlot
          have all : ∀ q ∈ first :: second :: rest, known.contains q = true := by
            simpa [atSlot, parentsReady, List.all_eq_true] using added
          intro q h
          exact valid _ (by simpa using all q h)

private def close (slots : Array SlotState) (known : List Nat) : Nat → List Nat
  | 0 => known
  | fuel+1 =>
    let next := grow slots known
    if next == known then known else close slots next fuel

private theorem close_sound (fuel : Nat) (valid : ∀ p ∈ known, CoveredBy slots roots p)
    (member : p ∈ close slots known fuel) : CoveredBy slots roots p := by
  induction fuel generalizing known with
  | zero => exact valid _ member
  | succ fuel ih =>
    simp only [close] at member
    split at member
    · exact valid _ member
    · exact ih (fun _ h => grow_sound valid h) member

def check (slots : Array SlotState) (roots : List Nat) (source : Nat) : Bool :=
  (close slots roots slots.size).contains source

theorem check_sound (ok : check slots roots source = true) : CoveredBy slots roots source :=
  close_sound _ (fun _ h => .named h) (by simpa [check] using ok)

private theorem ofPath (path : BorrowPath slots root source) (named : root ∈ roots) :
    CoveredBy slots roots source := by
  induction path with
  | direct edge => exact .projection edge (.named named)
  | extend _ edge ih => exact .projection edge (ih named)

/-- Single-origin projections take the same short walk as before. A join
    of unrelated origins requires the universal check. -/
def accepts (slots : Array SlotState) (roots : List Nat) (source : Nat) : Bool :=
  roots.any (fun root => BorrowPath.reaches slots root source slots.size) || check slots roots source

theorem accepts_sound (ok : accepts slots roots source = true) : CoveredBy slots roots source := by
  rcases (Bool.or_eq_true_iff.mp ok) with direct | covered
  · obtain ⟨root, mem, found⟩ := List.any_eq_true.mp direct
    rcases BorrowPath.reaches_sound found with rfl | path
    · exact .named mem
    · exact ofPath path mem
  · exact check_sound covered

end CoveredBy

end Vive.Core
