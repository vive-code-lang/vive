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
  /-- The empty set of possible lenders in the frame lattice. A
      checked release establishes a nonempty set for each rebase. -/
  | unresolved
  deriving DecidableEq, Inhabited

/-- Control-flow joins commonly see the same immutable loan on both edges. -/
instance : BEq SlotState := ⟨fun a b =>
  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])⟩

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

def SlotState.isRead : SlotState → Bool
  | .borrowed .. | .child .. | .alternatives .. | .unresolved => true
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

/-- Answer a group of loan checks against one frame. -/
structure LoanRoots where
  contains : Nat → Bool

def SlotState.loanRoots (s : Array SlotState) (_queries : List Nat) : LoanRoots :=
  ⟨SlotState.hasLoan s⟩

private def collectParents (roots : Std.HashSet Nat) (s : SlotState) :=
  roots.insertMany s.parents

-- A single check needs no index. Multiple checks share one set of surviving parents.
private def loanRoots (s : Array SlotState) (queries : List Nat) : LoanRoots :=
  if queries.tail.isEmpty then ⟨SlotState.hasLoan s⟩ else ⟨(s.foldl collectParents {}).contains⟩

@[csimp] private theorem loanRoots_eq : SlotState.loanRoots = loanRoots := by
  funext s queries
  unfold SlotState.loanRoots loanRoots
  split
  · rfl
  · apply congrArg LoanRoots.mk
    funext i
    have all (xs : List SlotState) (roots : Std.HashSet Nat) :
        i ∈ xs.foldl collectParents roots ↔ i ∈ roots ∨ xs.any (·.retains i) := by
      induction xs generalizing roots with
      | nil => simp
      | cons x xs ih => simp [ih,collectParents,SlotState.mem_parents,or_assoc]
    apply Bool.eq_iff_iff.mpr
    simpa [SlotState.hasLoan] using (all s.toList {}).symm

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

/-- Follow only exact projections, stopping when a slot already meets the goal.
    A bound of one step per slot suffices for a simple path. -/
@[specialize] private def follows (via done : Nat → Bool) (slots : Array SlotState)
    (source fuel : Nat) : Bool :=
  done source || match fuel with
    | 0 => false
    | n+1 => match slots[source]? with
      | some (.borrowed parent _) => via source && follows via done slots parent n
      | _ => false

private theorem follows_sound {goal : Nat → Prop} (hit : follows via done slots source fuel)
    (root : ∀ i, done i → goal i)
    (projection : ∀ i p field, via i → slots[i]? = some (.borrowed p field) → goal p → goal i) :
    goal source := by
  induction fuel generalizing source with
  | zero => exact root _ (by simpa [follows] using hit)
  | succ fuel ih =>
    rw [follows, Bool.or_eq_true] at hit
    rcases hit with hit | hit
    · exact root _ hit
    split at hit
    · rename_i p field edge
      obtain ⟨step,reached⟩ := Bool.and_eq_true_iff.mp hit
      exact projection _ _ _ step edge (ih reached)
    · contradiction

def BorrowPath.reaches (slots : Array SlotState) (root source : Nat) : Nat → Bool :=
  follows (fun _ => true) (root == ·) slots source

theorem BorrowPath.reaches_sound {slots : Array SlotState} {root source fuel : Nat}
    (h : reaches slots root source fuel = true) : root = source ∨ BorrowPath slots root source := by
  refine follows_sound (goal := fun i => root = i ∨ BorrowPath slots root i) h ?_ ?_
  · exact fun _ same => .inl (eq_of_beq same)
  · intro i p field _ edge prev
    rcases prev with rfl | path
    · exact .inr (.direct edge)
    · exact .inr (path.extend edge)

/-- Every possible immediate parent of a shared result stays protected while
    the result is live. A projection of that result also retains the result. -/
theorem SlotState.alternatives_protect {slots : Array SlotState} {child : Nat}
    (held : slots[child]? = some (.alternatives first second more))
    (parent : origin ∈ first :: second :: more) : hasLoan slots origin = true := by
  apply Array.any_eq_true'.mpr
  refine ⟨_, Array.mem_of_getElem? held, ?_⟩
  simpa [SlotState.retains, List.mem_cons, or_assoc] using parent

/-- A storage projection follows borrowed descriptors to the named roots.
    An owned position can depend on its anchor while its own fields live
    in separate storage. Such a position ends the path. -/
inductive CoveredBy (via : Nat → Bool) (slots : Array SlotState) (roots : List Nat) : Nat → Prop
  | named (mem : n ∈ roots) : CoveredBy via slots roots n
  | projection (loan : via n) (atSlot : slots[n]? = some (.borrowed parent field))
      (covered : CoveredBy via slots roots parent) : CoveredBy via slots roots n
  | choices (loan : via n) (atSlot : slots[n]? = some (.alternatives first second rest))
      (covered : ∀ p ∈ first :: second :: rest, CoveredBy via slots roots p) : CoveredBy via slots roots n

namespace CoveredBy

private abbrev Known := Std.HashSet Nat
private abbrev Users := Std.HashMap Nat (List Nat)

private def parentsOf (f : Array SlotState) (i : Nat) : List Nat :=
  match f[i]? with
  | some (.borrowed k _) => [k]
  | some (.alternatives a b rest) => a :: b :: rest
  | _ => []

private def enabled (via : Nat → Bool) (f : Array SlotState) (known : Known) (i : Nat) :=
  let ps := parentsOf f i
  !ps.isEmpty && ps.all known.contains && via i

private theorem enabled_sound (valid : ∀ i ∈ known, CoveredBy via f roots i)
    (yes : enabled via f known i = true) : CoveredBy via f roots i := by
  unfold enabled at yes
  obtain ⟨yes,loan⟩ := Bool.and_eq_true_iff.mp yes
  unfold parentsOf at yes
  split at yes
  · next p _ h => exact .projection loan h (valid p (by simpa using yes))
  · next a b rest h =>
    exact .choices loan h (fun p hp => valid p (by simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 p hp))
  · contradiction

private def links (es : List (Nat × Nat)) : Users :=
  es.foldr (fun (a,b) tab => tab.insert a (b :: tab.getD a [])) {}

private theorem linked (hit : (a,b) ∈ es) : b ∈ (links es).getD a [] := by
  induction es with
  | nil => simp at hit
  | cons hd tl ih =>
    obtain ⟨x,y⟩ := hd
    rcases List.mem_cons.mp hit with eq | more
    · cases eq; simp [links]
    · by_cases h : x = a <;> simp_all [links,Std.HashMap.getD_insert]

/-- Each newly justified parent wakes its users. Removing the reverse
    edges means even cycles terminate without an externally chosen bound. -/
private def walk (via : Nat → Bool) (frame : Array SlotState) (goal : Nat) (idx : Users) (todo : List Nat) (known : Known) : Bool :=
  if known.contains goal then true else match todo with
  | [] => false
  | i :: rest =>
    if !known.contains i && enabled via frame known i then
      let pending := idx.getD i [] ++ rest
      walk via frame goal (idx.erase i) pending (known.insert i)
    else walk via frame goal idx rest known
termination_by (idx.size,todo.length)
decreasing_by
  · by_cases hit : first ∈ idx
    · have nonempty := Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,hit⟩
      rw [Std.HashMap.isEmpty_eq_size_eq_zero] at nonempty
      have pos : idx.size > 0 := Nat.pos_of_ne_zero (by simpa using nonempty)
      apply Prod.Lex.left
      simp only [Std.HashMap.size_erase,if_pos hit]
      omega
    · rw [Std.HashMap.size_erase,if_neg hit,Std.HashMap.getD_eq_fallback hit,List.nil_append]
      apply Prod.Lex.right; simp
  · apply Prod.Lex.right; simp

private theorem walk_exact (valid : ∀ i ∈ known, CoveredBy via frame roots i)
    (base : ∀ i ∈ roots, i ∈ known)
    (due : ∀ i, enabled via frame known i → i ∈ known ∨ i ∈ todo)
    (users : ∀ i j, i ∈ parentsOf frame j → i ∈ known ∨ j ∈ idx.getD i []) :
    walk via frame target idx todo known = true ↔ CoveredBy via frame roots target := by
  fun_induction walk via frame target idx todo known with
  | case1 idx todo known hit =>
    rw [walk.eq_def,if_pos hit]
    exact ⟨fun _ => valid _ (by simpa using hit),fun _ => rfl⟩
  | case2 idx known miss =>
    rw [walk,if_neg miss]
    have all (i) (ok : CoveredBy via frame roots i) : i ∈ known := by
      induction ok with
      | named h => exact base _ h
      | projection loan edge _ prev =>
        simpa using due _ (by simpa [enabled,parentsOf,edge,loan] using prev)
      | choices loan edge _ prev =>
        simpa using due _ (by simpa [enabled,parentsOf,edge,loan,List.all_eq_true] using prev)
    exact ⟨(fun h => by cases h),fun h => False.elim (miss (by simpa using all _ h))⟩
  | case3 idx known miss i rest accept pending ih =>
    dsimp [pending] at ih
    rw [walk,if_neg miss]
    simp only [accept,if_true]
    apply ih
    · intro j h
      rcases Std.HashSet.mem_insert.mp h with same | h
      · rw [← eq_of_beq same]; exact enabled_sound valid (Bool.and_eq_true_iff.mp accept).2
      · exact valid _ h
    · intro j h; simp [base j h]
    · intro j ready
      by_cases old : enabled via frame known j = true
      · rcases due _ old with done | queued
        · exact .inl (by simp [done])
        · rcases List.mem_cons.mp queued with rfl | later
          · exact .inl (by simp)
          · exact .inr (by simp [later])
      · have used : i ∈ parentsOf frame j := by
          apply Decidable.byContradiction
          intro unrelated
          apply old
          obtain ⟨parents,loan⟩ := Bool.and_eq_true_iff.mp ready
          obtain ⟨nonempty,marked⟩ := Bool.and_eq_true_iff.mp parents
          refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨nonempty,List.all_eq_true.mpr ?_⟩,loan⟩
          intro k hk
          have dk : i ≠ k := by rintro rfl; contradiction
          simpa [dk] using List.all_eq_true.mp marked _ hk
        rcases users _ _ used with done | later
        · simp [Std.HashSet.mem_iff_contains.mp done] at accept
        · exact .inr (by simp [later])
    · intro a b edge
      by_cases same : i = a
      · exact .inl (by simp [same])
      · simpa [same,Std.HashMap.getD_erase] using users _ _ edge
  | case4 idx known miss i rest skip ih =>
    rw [walk,if_neg miss]
    simp only [skip,if_false]
    apply ih valid base ?_ users
    intro j ready
    rcases due _ ready with done | queued
    · exact .inl done
    · rcases List.mem_cons.mp queued with rfl | later
      · exact .inl (by simpa [ready] using skip)
      · exact .inr later

private def indexUsers (frame : Array SlotState) :=
  links ((List.range frame.size).flatMap fun i => (parentsOf frame i).map (·,i))

private theorem listed (h : i ∈ parentsOf frame j) : j ∈ (indexUsers frame).getD i [] := by
  have bound : j < frame.size := by
    by_cases ok : j < frame.size
    · exact ok
    · simp [parentsOf,Array.getElem?_eq_none (Nat.le_of_not_gt ok)] at h
  exact linked (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr bound,List.mem_map_of_mem h⟩)

def check (via : Nat → Bool) (frame : Array SlotState) (roots : List Nat) (source : Nat) := Id.run do
  if roots.contains source then return true
  let known := Std.HashSet.ofList roots
  -- Follow exact links until every parent of the current slot is named.
  -- More complex alternatives still use the general worklist.
  if follows via (enabled via frame known) frame source frame.size then return true
  let users := indexUsers frame
  return walk via frame source users (roots.flatMap fun i => users.getD i []) known

theorem check_iff : check via frame roots source = true ↔ CoveredBy via frame roots source := by
  let known := Std.HashSet.ofList roots
  have base : ∀ i, i ∈ known ↔ i ∈ roots := by
    simp [known,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  have valid : ∀ i ∈ known, CoveredBy via frame roots i := fun i h => .named ((base i).mp h)
  unfold check
  dsimp
  split
  · next hit => exact ⟨fun _ => .named (by simpa using hit),fun _ => rfl⟩
  split
  · next hit =>
      have covered := follows_sound (goal := CoveredBy via frame roots) hit
        (fun _ => enabled_sound valid) (fun _ _ _ => .projection)
      exact ⟨fun _ => covered,fun _ => rfl⟩
  apply walk_exact valid (fun i => (base i).mpr) _ (fun _ _ h => .inr (listed h))
  intro i ready
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1
  cases ps : parentsOf frame i with
  | nil => simp [ps] at nonempty
  | cons p rest =>
    have mem : p ∈ parentsOf frame i := by simp [ps]
    have seen := Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp all p mem)
    exact .inr (List.mem_flatMap.mpr ⟨p,(base _).mp seen,listed mem⟩)

theorem check_sound (ok : check via slots roots source = true) : CoveredBy via slots roots source :=
  check_iff.mp ok

instance : Decidable (CoveredBy via frame roots source) :=
  decidable_of_iff _ check_iff

def accepts := check

theorem accepts_sound (ok : accepts via slots roots source = true) : CoveredBy via slots roots source :=
  check_sound ok

end CoveredBy

end Vive.Core
