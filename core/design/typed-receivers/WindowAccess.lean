import Std.Tactic

/-! A sufficient access condition for private typed entry parameters.
    This model assumes the emitter supplies complete object footprints and
    correctly attributes each access to its C pointer origin. -/
namespace TypedHead

structure Span where
  base : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def Span.touches (s : Span) (x : Nat) : Prop := s.base ≤ x ∧ x < s.base + s.bytes

def Span.within (s w : Span) : Prop :=
  w.base ≤ s.base ∧ s.base + s.bytes ≤ w.base + w.bytes

def Span.apart (a b : Span) : Prop :=
  a.base + a.bytes ≤ b.base ∨ b.base + b.bytes ≤ a.base

theorem within_touches {s w : Span} (bound : s.within w) (touch : s.touches x) : w.touches x := by
  unfold Span.within at bound
  unfold Span.touches at *
  omega

theorem apart_no_common {a b : Span} (apart : a.apart b) (left : a.touches x) (right : b.touches x) : False := by
  unfold Span.apart at apart
  unfold Span.touches at left right
  omega

structure Event where
  /-- A formal-derived address, or an independent origin such as a resident data pointer. -/
  via : Option Nat
  span : Span
  write : Bool
  deriving Repr

abbrev Windows := Nat → Span
abbrev Exclusive := Nat → Prop

def Separated (w : Windows) (selected : Exclusive) :=
  ∀ i j, selected i → i ≠ j → (w i).apart (w j)

def Classified (w : Windows) (selected : Exclusive) (e : Event) : Prop :=
  match e.via with
  | some j => e.span.within (w j)
  | none => ∀ i, selected i → e.span.apart (w i)

def Covered (w : Windows) (selected : Exclusive) (trace : List Event) : Prop :=
  ∀ e ∈ trace, Classified w selected e

theorem origin_of_touch (separation : Separated w selected)
    (qualified : Classified w selected e) (sel : selected i)
    (outer : (w i).touches x) (event : e.span.touches x) : e.via = some i := by
  cases via : e.via with
  | none =>
      have outside := (show ∀ k, selected k → e.span.apart (w k) from by
        simpa [Classified, via] using qualified) i sel
      exact False.elim (apart_no_common outside event outer)
  | some j =>
      by_cases eq : i = j
      · exact congrArg some eq.symm
      · have bound : e.span.within (w j) := by simpa [Classified, via] using qualified
        exact False.elim (apart_no_common (separation i j sel eq) outer (within_touches bound event))

/-- At a location accessed through this formal and modified in the block,
    every touching access must have the same origin. This is the access part
    of the C rule only, and presumes correct attribution and object extents. -/
def ExclusiveAccess (trace : List Event) (i : Nat) : Prop :=
  ∀ x, (∃ e ∈ trace, e.via = some i ∧ e.span.touches x) →
    (∃ e ∈ trace, e.write = true ∧ e.span.touches x) →
    ∀ e ∈ trace, e.span.touches x → e.via = some i

theorem access_ok (separation : Separated w selected) (coverage : Covered w selected trace)
    (sel : selected i) : ExclusiveAccess trace i := by
  intro x witness _ e mem touch
  obtain ⟨root, member, via, touched⟩ := witness
  have bound : root.span.within (w i) := by
    simpa [Classified, via] using coverage root member
  exact origin_of_touch separation (coverage e mem) sel (within_touches bound touched) touch

/-- Independent classification is compositional across nested callees and
    callbacks, provided they use the outer call's windows and origins. -/
theorem append_covered (pre : Covered w selected a) (post : Covered w selected b) :
    Covered w selected (a ++ b) := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact pre e h
  · exact post e h

/-- These are distinct storage classes in the staging wrapper. Backing is
    the live allocation containing a slot table's elements and flags. The
    two arrays are deliberately represented by one allocation. -/
inductive Place where
  | formal (index : Nat) | frame (index : Nat) | backing (index : Nat)

structure StagedCall where
  receiver : Nat
  formals : Windows
  frames : Windows
  backing : Windows
  formalsApart : ∀ j, receiver ≠ j → (formals receiver).apart (formals j)
  framesApart : ∀ j, (frames j).apart (formals receiver)
  backingApart : ∀ j, (backing j).apart (formals receiver)

def StagedCall.object (c : StagedCall) : Place → Span
  | .formal i => c.formals i | .frame i => c.frames i | .backing i => c.backing i

structure Access where
  place : Place
  offset : Nat
  bytes : Nat
  write : Bool

def Access.event (a : Access) (c : StagedCall) : Event :=
  let o := c.object a.place
  ⟨match a.place with | .formal i => some i | _ => none,
   ⟨o.base + a.offset, a.bytes⟩, a.write⟩

def Access.bounded (a : Access) (c : StagedCall) := a.offset + a.bytes ≤ (c.object a.place).bytes

private theorem sub_apart {s w r : Span} (sub : s.within w) (separated : w.apart r) : s.apart r := by
  unfold Span.apart Span.within at *
  omega

theorem staged_classified (c : StagedCall) (a : Access) (bounded : a.bounded c) :
    Classified c.formals (· = c.receiver) (a.event c) := by
  have inside : (a.event c).span.within (c.object a.place) := by
    unfold Access.bounded at bounded
    simp only [Access.event, Span.within]
    omega
  cases h : a.place with
  | formal i => simpa [Classified, Access.event, StagedCall.object, h] using inside
  | frame i =>
    simp only [Classified, Access.event, h]
    intro j selected
    subst j
    exact sub_apart (by simpa [Access.event, StagedCall.object, h] using inside) (c.framesApart i)
  | backing i =>
    simp only [Classified, Access.event, h]
    intro j selected
    subst j
    exact sub_apart (by simpa [Access.event, StagedCall.object, h] using inside) (c.backingApart i)

/-- Includes both staging memcpys and any finite worker trace. Each access
    is local to its declared representation object. The provider and facade
    furnish disjoint live storage; the numeric theorem cannot assign origins. -/
theorem staged_receiver_ok (c : StagedCall) (actions : List Access)
    (bounds : ∀ a ∈ actions, a.bounded c) :
    ExclusiveAccess (actions.map (·.event c)) c.receiver := by
  apply access_ok (w := c.formals) (selected := (· = c.receiver))
  · intro i j sel ne
    subst i
    exact c.formalsApart j ne
  · intro e mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact staged_classified c a (bounds a ha)
  · rfl

/-- For an occupied slot, both the complete element and its flag lie in
    the single block allocated by vv_host_slots_reserve, at any stride. -/
theorem slot_subobjects {i cap stride : Nat} (inRange : i < cap) :
    i * stride + stride ≤ cap * (stride + 1) ∧
    cap * stride + i + 1 ≤ cap * (stride + 1) := by
  have elem := Nat.mul_le_mul_right stride (show i + 1 ≤ cap from inRange)
  simp only [Nat.add_mul, Nat.one_mul] at elem
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- Two equal read-only views may legitimately overlap. -/
theorem no_modification (readOnly : ∀ e ∈ trace, e.write = false) : ExclusiveAccess trace i := by
  intro x _ modified
  obtain ⟨e, mem, writes, _⟩ := modified
  simp [readOnly e mem] at writes

/-- Separating two top-level parameter windows leaves an independent access
    through another pointer possible in the absence of a coverage premise. -/
theorem two_windows_insufficient :
    (Span.mk 0 120).apart ⟨128,64⟩ ∧
    ¬ ExclusiveAccess [⟨some 0,⟨0,1⟩,true⟩, ⟨none,⟨0,1⟩,false⟩] 0 := by
  constructor
  · exact Or.inl (by decide)
  · intro exclusive
    have rw : (Span.mk 0 1).touches 0 := by simp [Span.touches]
    have conflict := exclusive 0
      ⟨⟨some 0,⟨0,1⟩,true⟩, by simp, rfl, rw⟩
      ⟨⟨some 0,⟨0,1⟩,true⟩, by simp, rfl, rw⟩
      ⟨none,⟨0,1⟩,false⟩ (by simp) rw
    exact Option.noConfusion conflict

end TypedHead

#print axioms TypedHead.access_ok
#print axioms TypedHead.staged_receiver_ok
#print axioms TypedHead.slot_subobjects
#print axioms TypedHead.two_windows_insufficient
