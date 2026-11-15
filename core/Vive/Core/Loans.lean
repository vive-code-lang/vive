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

def SlotState.parents : SlotState → List Nat
  | .loan roots => roots.roots
  | .child owner _ => [owner]
  | .partitioned roots _ => roots
  | _ => []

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

private theorem SlotState.mem_parents (state : SlotState) :
    i ∈ state.parents ↔ state.retains i = true := by
  cases state <;> simp [parents,retains,List.contains_iff_mem]
  rename_i origin
  cases origin <;> simp [LoanOrigin.roots,or_assoc,List.contains_iff_mem]

private def SlotState.joinedParents (left right : SlotState) (size : Nat) :=
  ((Std.HashSet.ofList (left.parents ++ right.parents)).toList.filter (· < size)).mergeSort

/-- Both incoming states must be live read loans. Slot order gives their
    union a canonical representation independent of predecessor order. -/
def SlotState.joinReads? (left right : SlotState) (size : Nat) : Option SlotState :=
  if left.isRead && right.isRead then
    match joinedParents left right size with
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
  · generalize members : joinedParents left right size = parents at merged
    cases parents with
    | nil => simp at merged
    | cons first rest =>
      have eq : fromOrigins first rest = joined := Option.some.inj merged
      rw [← eq, fromOrigins_retains, ← members]
      simp [joinedParents,valid,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,mem_parents]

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

private def parents : SlotState → List Nat
  | .borrowed p _ => [p]
  | .alternatives a b rest => a :: b :: rest
  | _ => []

private def derivation (slots : Array SlotState) (roots : List Nat) (source : Nat) : List Nat := Id.run do
  let mut users : Std.HashMap Nat (List Nat) := {}
  let mut needed := #[]
  for (s,i) in slots.toList.zipIdx do
    let ps := parents s
    needed := needed.push ps.length
    for p in ps do users := users.alter p fun old => some (i :: old.getD [])
  let mut known : Std.HashSet Nat := Std.HashSet.ofList roots
  let mut queue := known.toList
  let mut result := []
  while true do
    let p :: rest := queue | break
    queue := rest
    for child in users.getD p [] do
      if known.contains child then continue
      needed := needed.modify child (·-1)
      if needed[child]! == 0 then
        known := known.insert child
        result := child :: result
        if child == source then return result.reverse
        queue := child :: queue
  return result.reverse

private def ready (seen : Std.HashSet Nat) : SlotState → Bool
  | .borrowed p _ => seen.contains p
  | .alternatives a b rest => (a :: b :: rest).all seen.contains
  | _ => false

private def validate (slots : Array SlotState) (source : Nat) (seen : Std.HashSet Nat) :
    List Nat → Bool
  | [] => seen.contains source
  | child :: rest =>
    (slots[child]?).any (ready seen) && validate slots source (seen.insert child) rest

private theorem validate_sound {seen : Std.HashSet Nat} {path : List Nat}
    (ok : validate slots source seen path = true)
    (known : ∀ x, seen.contains x = true → CoveredBy slots roots x) :
    CoveredBy slots roots source := by
  induction path generalizing seen with
  | nil => exact known source ok
  | cons child rest ih =>
    obtain ⟨accepted,tail⟩ := Bool.and_eq_true_iff.mp ok
    apply ih tail
    intro n h
    by_cases same : child = n
    · subst n
      cases atSlot : slots[child]? with
      | none => simp [atSlot] at accepted
      | some state =>
        cases state with
        | loan origin =>
          cases origin with
          | exact parent field => exact .projection atSlot (known parent (by simpa [atSlot,ready] using accepted))
          | alternatives first second rest =>
            apply CoveredBy.choices atSlot
            intro parent mem
            have all : (first :: second :: rest).all seen.contains := by simpa [atSlot,ready] using accepted
            exact known _ (List.all_eq_true.mp all _ mem)
          | product _ _ => simp [atSlot,ready] at accepted
        | _ => simp [ready,atSlot] at accepted
    · exact known n (by simpa [Std.HashSet.contains_insert,same,Ne.symm same] using h)

def check (slots : Array SlotState) (roots : List Nat) (source : Nat) : Bool :=
  let named := Std.HashSet.ofList roots
  named.contains source || validate slots source named (derivation slots roots source)

theorem check_sound (ok : check slots roots source = true) : CoveredBy slots roots source := by
  have known : ∀ x, (Std.HashSet.ofList roots).contains x = true → CoveredBy slots roots x := by
    intro x found
    exact .named (by simpa using found)
  rcases Bool.or_eq_true_iff.mp ok with named | traced
  · exact known _ named
  · exact validate_sound traced known

def accepts := check

theorem accepts_sound (ok : accepts slots roots source = true) : CoveredBy slots roots source :=
  check_sound ok

end CoveredBy

end Vive.Core
