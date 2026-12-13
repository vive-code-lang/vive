-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceLoans.Counts
import Vive.Core.Typing.Positions.Surviving

/-!
# Instruction typing before a join

A join may forget which field a loan projects, replace a disjoint child
with a read of its parent, or retain several possible parents. The state
on any incoming path carries at least as much information as the merged
state. `path_local_of_weaker` proves what the local typing rule guarantees
for each such state. `SupportedBy` traces parent indices in the typing
frame. `PathReturns.fixed_origin` retains the exact declared origin for
slots that cannot widen their parents.
-/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing

/-- Each possible origin of this slot leads to a declared root. The
    derivation counts a disjoint child as a loan of its parent, even when
    its exact field is absent from the context after a join. -/
inductive SupportedBy (f : Frame) (roots : List Nat) : Nat → Prop
  | named (mem : i ∈ roots) : SupportedBy f roots i
  | derived (slot : f[i]? = some s) (live : occupied s) (parents : ¬States.terminal s)
      (all : ∀ j ∈ s.parents, SupportedBy f roots j) : SupportedBy f roots i

/-- On a reached typed frame, a supported loan has a finite path to
    a named root even if the frame joins several possible parents. -/
theorem SupportedBy.reaches (h : SupportedBy f roots i) (known : Sourced f) :
    ∃ j ∈ roots, Vive.Analysis.Reachable.Reach [i] (fun k => .ok (WindowOrigins.parents f k)) j := by
  let path := Vive.Analysis.Reachable.Reach [i] (fun k => .ok (WindowOrigins.parents f k))
  have aux {k} (supported : SupportedBy f roots k) : path k → ∃ j ∈ roots, path j := by
    induction supported with
    | named m => exact fun first => ⟨_,m,first⟩
    | @derived k s slot _ has _ ih =>
      intro first
      have nonempty : s.parents ≠ [] := fun eq => has ⟨eq,fun lost => known k (lost ▸ slot)⟩
      cases ps : s.parents with
      | nil => contradiction
      | cons j js =>
        have next : j ∈ s.parents := ps ▸ List.mem_cons_self
        exact ih j next (first.step rfl (by simpa [WindowOrigins.parents,slot] using next))
  exact aux h (.root List.mem_cons_self)

theorem supported_of_covered (h : CoveredBy via f roots i) : SupportedBy f roots i := by
  induction h with
  | named mem => exact .named mem
  | projection _ slot _ ih =>
    exact .derived slot rfl (by simp [States.terminal, SlotState.parents, LoanOrigin.roots])
      (by simpa [SlotState.parents, LoanOrigin.roots] using ih)
  | choices _ slot _ ih => exact .derived slot rfl (by simp [States.terminal, SlotState.parents, LoanOrigin.roots]) ih

/-- Checking the named roots before searching their physical fields
    decides the same paths as checking the full family of lenders. -/
theorem window_accepts_iff {h : WindowHomes} :
    h.accepts window f roots i ↔ h.Covers window f roots i := by
  refine ⟨WindowHomes.accepts_sound,fun path => ?_⟩
  have reached := CoveredBy.check_iff.mpr path
  unfold WindowHomes.accepts
  dsimp only
  split
  · rfl
  cases window
  · contradiction
  · exact reached

theorem slot_of_fits (fit : Fits g a b) (h : b[i]? = some target) :
    ∃ s, a[i]? = some s ∧ Weakens (g.slot i) s target := by
  have bound : i < a.size := by
    rw [fit.1, ← fit.2.1]
    exact (Array.getElem?_eq_some_iff.mp h).1
  exact ⟨a[i], getElem?_pos a i bound, by simpa [h, bound] using fit.get i⟩

private theorem slot_in_merged (fit : Fits g a b) (h : a[i]? = some s) :
    ∃ t, b[i]? = some t ∧ Weakens (g.slot i) s t := by
  have bound : i < b.size := by
    rw [fit.2.1, ← fit.1]
    exact (Array.getElem?_eq_some_iff.mp h).1
  exact ⟨b[i], getElem?_pos b i bound, by simpa [h, bound] using fit.get i⟩

theorem reader_occupied (h : reader s) : occupied s := by
  cases s <;> simp [reader, occupied] at *

theorem occupied_of_weakens (h : Weakens slot s t) (live : occupied t) : occupied s := by
  rcases h with rfl | ⟨_, rfl, _⟩ | ⟨read, _⟩
  · exact live
  · contradiction
  · exact reader_occupied read

theorem holds_of_fits (fit : Fits g a b) (h : Holds b i live) : Holds a i live := by
  cases live with
  | false =>
    obtain ⟨s, slot, same | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩⟩ := slot_of_fits fit h
    · simpa [Holds, same] using slot
    · contradiction
    · contradiction
  | true =>
    obtain ⟨t, slot, held⟩ := h
    obtain ⟨s, actual, weak⟩ := slot_of_fits fit slot
    exact ⟨s, actual, occupied_of_weakens weak held⟩

theorem supported_of_fits (fit : Fits g a b) (h : SupportedBy b roots i) : SupportedBy a roots i := by
  induction h with
  | named mem => exact .named mem
  | derived slot held parents _ ih =>
    obtain ⟨s, actual, weak⟩ := slot_of_fits fit slot
    exact .derived actual (occupied_of_weakens weak held) (mt (States.terminal_widens weak) parents)
      (fun j hj => ih j (States.parents weak hj))

theorem available_of_fits (fit : Fits g a b) (h : Available b i w) : Available a i w := by
  intro s mem parent
  obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at slot
  obtain ⟨t, hit, weak⟩ := slot_in_merged fit slot
  obtain ⟨win, hw, j, child, out⟩ := h t (by simpa using Array.mem_of_getElem? hit) (States.parents weak parent)
  cases t <;> try contradiction
  rcases weak with rfl | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact ⟨win, hw, j, child, out⟩
  · contradiction
  · contradiction


private theorem partitioned_of_fits {i : Nat} (fit : Fits g a b) (h : b[i]? matches some (.partitioned ..)) :
    a[i]? matches some (.partitioned ..) := by
  split at h <;> try contradiction
  rename_i _ _ hit
  obtain ⟨_, slot, same | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩⟩ := slot_of_fits fit hit
  · simp [slot, same]
  · contradiction
  · contradiction

theorem access_of_fits (fit : Fits g a b) (h : Access g b op role i) : Access g a op role i := by
  cases role with
  | actual => trivial
  | read | address => exact holds_of_fits fit h
  | update => exact ⟨holds_of_fits fit h.1, available_of_fits fit h.2⟩
  | take => exact ⟨holds_of_fits fit h.1, h.2.imp_right (available_of_fits fit)⟩
  | clear => exact h.imp_right fun ⟨can, free⟩ => ⟨can, available_of_fits fit free⟩
  | write =>
    simp only [Access] at h ⊢
    by_cases returning : restoresOctets op <;> simp only [returning, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact holds_of_fits fit h
    obtain ⟨free, next⟩ := h
    refine ⟨free.imp_right (available_of_fits fit), ?_⟩
    rcases next with allowed | ⟨part, split⟩
    · exact .inl (allowed.imp_right (holds_of_fits fit))
    exact .inr ⟨part, partitioned_of_fits fit split⟩

/-- A merge may forget an interval, but cannot introduce one. -/
private theorem precise (weak : Weakens slot s t) (sep : t.apart r) : s = t := by
  unfold SlotState.apart at sep
  split at sep <;> try contradiction
  rcases weak with rfl | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ <;> first | rfl | contradiction

private theorem retainedField {op : Op} (weak : Weakens slot s t)
    (used : op.projectsApart i t) : op.projectsApart i s := by
  unfold Op.projectsApart at used
  split at used <;> try contradiction
  cases precise weak used.2
  exact used

private theorem parents_in_merged (fit : Fits g a b) (slot : (s, i) ∈ a.toList.zipIdx) :
    ∃ t, (t, i) ∈ b.toList.zipIdx ∧ Weakens (g.slot i) s t := by
  have hit := List.mem_zipIdx_iff_getElem?.mp slot
  rw [Array.getElem?_toList] at hit
  obtain ⟨t, target, weak⟩ := slot_in_merged fit hit
  exact ⟨t, List.mem_zipIdx_iff_getElem?.mpr (by simpa using target), weak⟩

theorem canBorrow_of_fits (fit : Fits g a b) (ok : CanBorrow b src) : CanBorrow a src := by
  unfold CanBorrow at ok ⊢
  split at ok
  · apply FieldRange.available_iff.mpr
    intro s mem parent
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨t,merged,weak⟩ := parents_in_merged fit (s := s) (i := i) (List.mem_zipIdx_iff_getElem?.mpr hit)
    have sep := FieldRange.available_iff.mp ok t (List.fst_mem_of_mem_zipIdx merged) (States.parents weak parent)
    exact (precise weak sep).symm ▸ sep
  · exact available_of_fits fit ok

theorem separates_of_fits (fit : Fits g a b) (h : Separates g b op) : Separates g a op := by
  refine ⟨h.1.imp_right ?_, h.2.imp_right (fun rest => rest.imp_right ?_)⟩
  · rintro separate ⟨s, i⟩ slot exclusive operand member role parent
    obtain ⟨t, merged, sub⟩ := parents_in_merged fit slot
    exact retainedField sub (separate (t, i) merged exclusive operand member role (States.parents sub parent))
  · intro separate
    dsimp only [PlaceAccess] at separate ⊢
    intro operand member writing
    obtain ⟨others, parents⟩ := separate operand member writing
    refine ⟨others, ?_⟩
    intro s slot i parent
    obtain ⟨k, hit⟩ := List.mem_iff_getElem?.mp slot
    obtain ⟨t, merged, sub⟩ := parents_in_merged fit (s := s) (i := k) (List.mem_zipIdx_iff_getElem?.mpr hit)
    exact parents t (List.fst_mem_of_mem_zipIdx merged) i (States.parents sub parent)

/-! ## Loan contracts at calls and returns -/

/-- The individual incoming state fits the declared loan. For slots
    without loan widening (including owned products), this requires the
    exact origin. A widened reader keeps only parents from the contract. -/
def FitsOrigin (g : Env) (f : Frame) (i : Nat) (src : Roots) : Prop :=
  Found f[i]? fun s => Weakens (g.slot i) s (.loan src)

theorem FitsOrigin.supported (h : FitsOrigin g f i src) : SupportedBy f src.roots i := by
  obtain ⟨_, slot, weak⟩ := h
  refine .derived slot (occupied_of_weakens weak rfl) ?_ (fun _ hj => .named (States.parents weak hj))
  exact mt (States.terminal_widens weak) (by cases src <;> simp [States.terminal, SlotState.parents, LoanOrigin.roots])

theorem FitsOrigin.exact (h : FitsOrigin g f i src) (fixed : (g.ty i).isLoan = false) :
    f[i]? = some (.loan src) := by
  obtain ⟨_, slot, same | ⟨_, bad, _⟩ | ⟨_, bad, _⟩⟩ := h
  · exact same ▸ slot
  · contradiction
  · exact Bool.noConfusion (fixed.symm.trans bad)

theorem loan_of_fits (fit : Fits g a b) (fixed : (g.ty i).isLoan = false)
    (h : b[i]? = some (.loan src)) : a[i]? = some (.loan src) :=
  FitsOrigin.exact (slot_of_fits fit h) fixed

def PathFrom (g : Env) (f : Frame) (dst : Nat) (src : Roots) : Prop :=
  ∀ expected ∈ (g.roots dst).toList, ∀ parent ∈ src.roots,
    SupportedBy f (g.windowHomes.lenders (g.ty dst).isWindow expected.roots f.size) parent

private theorem supported_window (fit : Fits g a b) (h : g.windowHomes.Covers view b roots i) :
    SupportedBy a (g.windowHomes.lenders view roots a.size) i := by
  rw [fit.1, ←fit.2.1]
  exact supported_of_fits fit (supported_of_covered h)

theorem path_from_of_fits (fit : Fits g a b) (h : From g b i src) : PathFrom g a i src :=
  fun _ expected _ parent => supported_window fit (h _ expected _ parent)

/-- On each incoming path, the actual has the declared occupancy, writes
    have access to their windows, and each required loan has the roots
    declared in the call contract. -/
def PathFormal (g : Env) (f : Frame) (q : Proc) (args : List Nat) (i : Nat) (s : Slot) : Prop :=
  Holds f i s.live ∧
  (s.ty.isBorrowed = false → Available f i
    (if args.head? = some i then ChildLoans.callWindows? g.caller q args else none)) ∧
  ((s.ty.byteCarrier == .mutbytes) → ∀ h ∈ f.toList.zipIdx, i ∈ h.1.parents →
    ∃ a ∈ args.zip q.args, a.1 = h.2 ∧ a.2.live ∧ a.2.ty.mutablePosition g.records) ∧
  ∀ src ∈ (formalRoots q args s).toList,
    if s.ty.isBorrowed then PathFrom g f i src
    else g.roots i = some src ∧ (s.live → FitsOrigin g f i src)

theorem path_formal_of_fits (fit : Fits g a b) (h : Formal g b q args i s) : PathFormal g a q args i s := by
  obtain ⟨held, access, mutable, origins⟩ := h
  refine ⟨holds_of_fits fit held, fun h => available_of_fits fit (access h), ?_, ?_⟩
  · rintro writes ⟨state, j⟩ slot parent
    obtain ⟨t, merged, sub⟩ := parents_in_merged fit slot
    exact mutable writes (t, j) merged (States.parents sub parent)
  · intro src member
    have need := origins src member
    split <;> rename_i mode <;> simp only [mode, if_true, if_false] at need
    · exact path_from_of_fits fit need
    · exact ⟨need.1, fun held => slot_of_fits fit (need.2 held)⟩


/-- Returning arguments have the occupancy declared for that exit. A result
    with a specified origin fits its contract directly or is a window backed
    by the specified roots. Locals are vacant unless their declaration
    permits forgetting them or supplies their bytes. -/
def PathReturns (g : Env) (f : Frame) (ok : Bool) : Prop :=
  ∀ pair ∈ g.slots.toList.zipIdx, let s := pair.1; let i := pair.2
    if i < g.caller.args.length then
      Holds f i (g.caller.liveOnExit ok s) ∧
      (g.caller.liveOnExit ok s → ∀ want ∈ (g.roots i).toList,
        FitsOrigin g f i want ∨
          (s.ty.isWindow ∧ SupportedBy f (g.windowHomes.lenders s.ty.isWindow want.roots f.size) i ∧
            ∀ j ∈ (f[i]?.getD .vacant).parents, (g.ty j).isExclusiveView → (g.roots j).isNone))
    else forgettable s ∨ s.byteSource.isSome ∨ Holds f i false

theorem path_returns_of_fits (fit : Fits g a b) (h : Returns g b ok) : PathReturns g a ok := by
  rintro ⟨s, i⟩ member
  have result := h (s, i) member
  dsimp only at result ⊢
  split <;> rename_i arg <;> simp only [arg, if_true, if_false] at result
  · refine ⟨holds_of_fits fit result.1, ?_⟩
    intro live src bound
    rcases result.2 live src bound with loan | ⟨window, covered, roots⟩
    · exact .inl (slot_of_fits fit loan)
    · exact .inr ⟨window, supported_window fit covered,
        fun _ parent => roots _ (States.parents (fit.get i) parent)⟩
  · exact result.imp_right fun rest => rest.imp_right (holds_of_fits fit)

private theorem SupportedBy.lenders (path : SupportedBy f roots i) (h : WindowHomes) :
    SupportedBy f (h.lenders view roots f.size) i := by
  induction path with
  | named mem => exact .named (h.named mem)
  | derived at_ live parents _ ih => exact .derived at_ live parents ih

theorem PathReturns.supported (exit : PathReturns g f ok) (slot : g.slots[i]? = some s)
    (arg : i < g.caller.args.length) (held : g.caller.liveOnExit ok s) (roots : g.roots i = some src) :
    SupportedBy f (g.windowHomes.lenders s.ty.isWindow src.roots f.size) i := by
  have result := exit (s, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using slot))
  simp only [arg, if_true] at result
  rcases result.2 held src (by simp [roots]) with loan | ⟨_, covered, _⟩
  · exact loan.supported.lenders _
  · exact covered

/-- A scoped result that cannot widen its roots retains its declared
    origin, including the order of its components. -/
theorem PathReturns.fixed_origin (exit : PathReturns g f ok) (slot : g.slots[i]? = some s)
    (arg : i < g.caller.args.length) (held : g.caller.liveOnExit ok s) (roots : g.roots i = some src)
    (fixed : s.ty.isLoan = false) : f[i]? = some (.loan src) := by
  have result := exit (s, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using slot))
  simp only [arg, if_true] at result
  rcases result.2 held src (by simp [roots]) with loan | ⟨window, _⟩
  · exact loan.exact (by simpa [Env.ty, Env.slot, slot] using fixed)
  cases ty : s.ty <;> simp [ty, Ty.isLoan, Ty.isWindow, Ty.isTypedView, Ty.isByteView] at fixed window

/-! ## Operation obligations and scoped products -/

private theorem position_of_fits (fit : Fits g a b) (h : Position g b w j i src) :
    Position g a w j i src := by
  obtain ⟨own, h₁, r, h₂, parent, h₃, check⟩ := h
  refine ⟨own, h₁, r, h₂, parent, h₃, ?_⟩
  by_cases plain : directParent r
  · simpa [plain] using check
  simp only [if_neg plain] at check ⊢
  obtain ⟨ix, hr, slot⟩ := check
  obtain ⟨_, hs, same | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩⟩ := slot_of_fits fit slot
  · exact ⟨ix, hr, hs.trans (congrArg some same)⟩
  · contradiction
  · contradiction

/-- A packed read traces every possible parent back to the wrapper's roots.
    Nested positions keep their declared role and exact field projection. -/
def PathProduct (g : Env) (f : Frame) (w : Nat) (ids : List Nat) (packing : Bool) : Prop :=
  ∀ src ∈ (g.roots w).toList,
    (∀ parent ∈ src.roots, Holds f parent true ∧ parent ∉ ids) ∧
    (!packing → f[w]? = some (.loan src)) ∧
    ∀ pair ∈ ids.zipIdx, let i := pair.1
      if (g.ty i).isLoan then packing → SupportedBy f src.roots i
      else (g.roots i).isSome → Position g f w pair.2 i src ∧
        (packing → f[i]? = (g.roots i).map SlotState.loan)

private theorem path_product_of_fits (fit : Fits g a b) (fixed : !packing → (g.ty w).isLoan = false)
    (h : Product g b w ids packing) : PathProduct g a w ids packing := by
  intro src mem
  obtain ⟨live, loan, fields⟩ := h src mem
  refine ⟨fun p hp => ⟨holds_of_fits fit (live p hp).1, (live p hp).2⟩,
    fun out => loan_of_fits fit (fixed out) (loan out), ?_⟩
  rintro ⟨i, j⟩ pair
  have checked := fields (i, j) pair
  by_cases read : (g.ty i).isLoan
  · simp only [read, if_true] at checked ⊢
    exact fun enter => supported_of_fits fit (supported_of_covered (checked enter))
  simp only [if_neg read] at checked ⊢
  intro named
  obtain ⟨position, origin⟩ := checked named
  refine ⟨position_of_fits fit position, fun enter => ?_⟩
  obtain ⟨_, got⟩ := Option.isSome_iff_exists.mp named
  rw [got] at origin ⊢
  exact loan_of_fits fit (Bool.eq_false_iff.mpr read) (origin enter)

private theorem unpack_of_fits (fit : Fits g a b) (fixed : (g.ty w).isLoan = false)
    (h : Product g b w ids false) : Product g a w ids false := by
  simpa only [Product, PathProduct, Bool.false_eq_true, false_implies] using
    path_product_of_fits fit (fun _ => fixed) h

private theorem fit_set (fit : Fits g a b) (i) (s) :
    Fits g (a.setIfInBounds i s) (b.setIfInBounds i s) := by
  refine ⟨by simp [fit.1], by simp [fit.2.1], ?_⟩
  intro j mem
  simp only [Array.getElem?_setIfInBounds, fit.1, fit.2.1]
  split
  · exact .inl rfl
  · exact fit.get j

private theorem fit_result (fit : Fits g a b) : Fits g (result g a op ok) (result g b op ok) := by
  simp only [result, fit.writes]
  generalize updates g b op ok = xs
  induction xs generalizing a b with
  | nil => exact fit
  | cons x xs ih => exact ih (fit_set fit _ _)

private theorem retained (fit : Fits g a b) (inA : i < a.size) (h : a[i]!.retains root) :
    b[i]!.retains root := by
  have inB : i < b.size := by simpa [fit.1, fit.2.1] using inA
  have weak := fit.get i
  simp [getElem!_pos, inA, inB] at h weak ⊢
  exact (Vive.Core.Check.PlaceLoans.retained _).mpr (States.parents weak ((Vive.Core.Check.PlaceLoans.retained _).mp h))

private theorem has_loan (fit : Fits g a b) (h : SlotState.hasLoan a root) : SlotState.hasLoan b root := by
  obtain ⟨i, hi, held⟩ := Array.any_eq_true.mp h
  have can := retained fit hi (by simpa [getElem!_pos, hi] using held)
  have hi' : i < b.size := by simpa [fit.1, fit.2.1] using hi
  exact Array.any_eq_true.mpr ⟨i, hi', by simpa [getElem!_pos, hi'] using can⟩

private theorem can_pack_mutable (fit : Fits g a b) (h : ScopedRecords.canPackMutable b slot dst root) :
    ScopedRecords.canPackMutable a slot dst root := by
  simp only [ScopedRecords.canPackMutable, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  rcases h with no | ⟨live, checked⟩
  · left
    exact Bool.eq_false_iff.mpr (fun held => Bool.noConfusion (no.symm.trans (has_loan fit held)))
  refine .inr ⟨live, List.all_eq_true.mpr ?_⟩
  intro i hi
  by_cases held : a[i]!.retains root
  · have inB : i < b.size := by simpa [fit.1, fit.2.1] using hi
    have ok := ScopedRecords.covered_mutable_position checked inB (retained fit (List.mem_range.mp hi) held)
    simp [ok]
  simp [held]

/-- A call or packed value may carry a more precise loan along a path.
    Mutable packing checks the residual loans after the fields move.
    The remaining instructions use their original obligations directly. -/
def PathObligations (g : Env) (f : Frame) : Op → Prop
  | .call name _ args _ => Found (g.callee name) fun q =>
      ∀ p ∈ args.zip q.args, PathFormal g f q args p.1 p.2
  | op@(.pack w ids) | op@(.inject w _ ids) => PathProduct g f w ids true ∧ MutableAccess g f op w
  | op => Obligations g f op

private theorem ticket_fixed (typed : Ticket g i view) : (g.ty i).isLoan = false := by
  have h := typed.1
  split at h
  · rename_i ty
    rw [ty]; rfl
  · contradiction

private theorem not_loan (h : t.isBorrowed = false) : Ty.isLoan t = false := by
  cases t <;> first | rfl | contradiction

private theorem unpack_fixed (h : Shape g (.unpack w ids)) : (g.ty w).isLoan = false := by
  cases ty : g.ty w <;> try rfl
  all_goals simp only [Shape, ty] at h
  all_goals cases h.2

private theorem case_fixed (h : Shape g (.caseOf w tag ids false)) : (g.ty w).isLoan = false := by
  cases ty : g.ty w <;> try rfl
  all_goals simp only [Shape, ty] at h
  all_goals cases h.2

theorem path_obligations_of_fits (fit : Fits g a b) (typed : HasOperands g op)
    (h : Obligations g b op) : PathObligations g a op := by
  cases op with
  | call =>
    obtain ⟨q, hit, args⟩ := h
    exact ⟨q, hit, fun p m => path_formal_of_fits fit (args p m)⟩
  | endLoans => exact fun i mem => available_of_fits (fit_result fit) (h i mem)
  | bank bank =>
    cases bank with
    | cleanup =>
      exact fun i mem clean => available_of_fits fit (h i (by simpa [fit.1, fit.2.1] using mem) clean)
    | _ => trivial
  | destination act =>
    cases act with
    | fill => exact loan_of_fits fit (ticket_fixed typed.1.1) h
    | cancel => exact loan_of_fits fit (ticket_fixed typed.1) h
    | _ => trivial
  | move => exact fun src hit => loan_of_fits fit (not_loan typed.1.2.2) (h src hit)
  | object o => cases o <;> first | trivial | exact holds_of_fits fit h
  | take | stake | compactNext | compactNextBack => exact holds_of_fits fit h
  | hash => exact available_of_fits fit h
  | equal | compareKeys => exact ⟨available_of_fits fit h.1, available_of_fits fit h.2⟩
  | pack | inject =>
    refine ⟨path_product_of_fits fit (by simp) h.1, fun mutableView => ?_⟩
    rcases h.2 mutableView with ⟨allowed, part⟩ | valid
    · exact .inl ⟨allowed, partitioned_of_fits fit part⟩
    · exact .inr fun src hit => can_pack_mutable (fit_set (fit_result fit) _ _) (valid src hit)
  | unpack => exact unpack_of_fits fit (unpack_fixed typed.1) h
  | caseOf _ _ _ borrow =>
    cases borrow
    · exact unpack_of_fits fit (case_fixed typed.1) h
    · trivial
  | _ => trivial

/-! ## Instruction typing -/

/-- All operands remain accessible with their declared roles and separation.
    Each source or window required by the instruction rule in any context
    supplies the corresponding backing or exclusivity on this path. -/
structure PathReads (g : Env) (f : Frame) (op : Op) : Prop where
  words : ∀ i ∈ (operands op).2, Holds f i true
  access : ∀ ref ∈ (operands op).1, Access g f op ref.1 ref.2
  backing : ∀ i src, (∀ t, Reads g t op → From g t i src) → PathFrom g f i src
  exclusive : ∀ i w, (∀ t, Reads g t op → Available t i w) → Available f i w
  lending : ∀ src, (∀ t, Reads g t op → CanBorrow t src) → CanBorrow f src
  separate : Separates g f op
  obligations : PathObligations g f op

theorem path_reads_of_fits (fit : Fits g a b) (typed : HasOperands g op)
    (h : Reads g b op) : PathReads g a op := by
  exact ⟨fun _ i => holds_of_fits fit (h.1 _ i), fun _ ref => access_of_fits fit (h.2.1 _ ref).1,
    fun _ _ source => path_from_of_fits fit (source b h),
    fun _ _ window => available_of_fits fit (window b h), fun _ loan => canBorrow_of_fits fit (loan b h),
    separates_of_fits fit h.2.2.1,
    path_obligations_of_fits fit typed h.2.2.2⟩

theorem PathReads.formals (h : PathReads g f (.call name types args windows)) :
    Found (g.callee name) fun q => ∀ arg ∈ args.zip q.args, PathFormal g f q args arg.1 arg.2 :=
  h.obligations

theorem PathReads.borrow (h : PathReads g f (.borrow dst parent path)) :
    PathFrom g f dst (.exact parent path.loanField) := by
  apply h.backing
  intro t read
  have slot := (read.2.1 (.write, dst) (List.mem_cons_of_mem _ List.mem_cons_self)).2
  exact (slot rfl _ List.mem_cons_self).1

/-- The local instruction judgment for an individual path. The incoming
    context retains that path's immediate loan parents. -/
inductive PathLocal (g : Env) (s : Point) : Instr → Prop
  | jump : PathLocal g s (.jump k)
  | fault : PathLocal g s .fault
  | ret : PathReturns g s.frame ok → PathLocal g s (.ret ok)
  | step : HasOperands g op → PathReads g (retire g s.frame op) op → PathLocal g s (.step op y n)

/-- The merged local rule discharges the requirements on each finer path. -/
theorem path_local_of_weaker (fit : Weaker g a b) (h : Local g b ins) : PathLocal g a ins := by
  cases h with
  | jump => exact .jump
  | fault => exact .fault
  | ret post => exact .ret (path_returns_of_fits fit.1 post)
  | step types reads => exact .step types (path_reads_of_fits (fit.1.retired _) types reads)

end ViveProofs.Typing
