-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Execution

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (role registers arguments NoLocals)
open FrameOccupancy.Composition (Inputs Outputs)

variable {exterior input active outgoing : Counts} {pool : Pool} {i : Nat}

theorem hasOwner (xs : Option Cells) : 0 < presence xs ↔ xs.isSome := by cases xs <;> simp [presence]

theorem pending_ticket : 0 < reservations slots i ↔
    ∃ xs, slots = some xs ∧ xs[i]? = some .reserved := by
  cases slots with
  | none => simp [reservations]
  | some xs =>
    cases c : xs[i]? with
    | none => simp [reservations,Linear.reserved,c]
    | some cell => cases cell <;> simp [reservations,Linear.reserved,c]

theorem Ledger.owns (h : Ledger tags m f) (pool : Pool) :
    0 < f (.owner pool) ↔ ∃ xs, Opened tags pool.ty m pool.id xs := by
  rw [h.owners,hasOwner,Option.isSome_iff_exists]
  simp only [cells_iff]

theorem Ledger.reserved (h : Ledger tags m f) (pool : Pool) (i : Nat) :
    0 < f (.ticket pool i) ↔ ∃ xs, Opened tags pool.ty m pool.id xs ∧ xs[i]? = some .reserved := by
  rw [h.tickets,pending_ticket]
  simp only [cells_iff]

theorem Ledger.outsideOwner (h : Ledger tags m (plus active exterior)) (held : 0 < exterior (.owner pool)) :
    active (.owner pool) = 0 ∧ ∃ xs, Opened tags pool.ty m pool.id xs := by
  have single := h.unique pool
  unfold plus at single
  exact ⟨by omega, (h.owns pool).mp (by unfold plus; omega)⟩

theorem Ledger.outsideTicket (h : Ledger tags m (plus active exterior)) (held : 0 < exterior (.ticket pool i)) :
    active (.ticket pool i) = 0 ∧ ∃ xs, Opened tags pool.ty m pool.id xs ∧ xs[i]? = some .reserved := by
  have single := h.tickets pool i
  have atMost : reservations (cells tags m pool) i ≤ 1 := by unfold reservations; split <;> omega
  unfold plus at single
  exact ⟨by omega, (h.reserved pool i).mp (by unfold plus; omega)⟩

/-- A reservation left with the caller is still present at every observed
    prefix. Neither a worker nor one of its parked frames holds its ticket. -/
theorem Ledger.unpassed (after : Ledger later n (plus active exterior)) (before : Ledger tags m (plus input exterior))
    (store : Opened tags pool.ty m pool.id xs) (cell : xs[i]? = some .reserved) (unpassed_ : input (.ticket pool i) = 0) :
    active (.ticket pool i) = 0 ∧ ∃ ys, Opened later pool.ty n pool.id ys ∧ ys[i]? = some .reserved := by
  have issued := (before.reserved pool i).mpr ⟨_,store,cell⟩
  exact after.outsideTicket (by simpa [plus,unpassed_] using issued)

theorem Ledger.lent (after : Ledger later n (plus active exterior)) (before : Ledger tags m (plus input exterior))
    (store : Opened tags pool.ty m pool.id xs) (borrowed : input (.owner pool) = 0) :
    active (.owner pool) = 0 ∧ ∃ ys, Opened later pool.ty n pool.id ys := by
  have issued := (before.owns pool).mpr ⟨_,store⟩
  exact after.outsideOwner (by simpa [plus,borrowed] using issued)

/-- A pool lives beyond return only when its owner was retained outside
    the call or published in the result. -/
theorem Ledger.survives (h : Ledger tags m (plus outgoing exterior)) (pool : Pool) :
    (∃ xs, Opened tags pool.ty m pool.id xs) ↔ 0 < outgoing (.owner pool) ∨ 0 < exterior (.owner pool) := by
  rw [← h.owns]
  unfold plus
  omega

/-- Parameters can include aliased arena views and live tickets. -/
def BorrowsOnly (d : Proc) := ∀ i ∈ arguments d, role d i ≠ some .pool
instance : Decidable (BorrowsOnly d) := by unfold BorrowsOnly; infer_instance

theorem BorrowsOnly.count (none : BorrowsOnly d) (free : NoLocals d s) (pool) :
    Scoped.count d s (.owner pool) = 0 := by
  rw [noLocals free]
  apply weight.zero
  intro i hit
  have absent : credit d s i ≠ some (.owner pool) := fun found => none _ hit (ownerType found).1
  simp [cost,unit,absent]

private theorem argsOnly (arity : args.size = d.args.length) : NoLocals d args := by
  intro i _ past
  rw [CallInventory.value_eq_join,getElem?_neg args i (by omega)]
  rfl

variable {c : Arena.Certificate src p entry}

theorem Certificate.samePools (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m exterior) (borrowed : BorrowsOnly c.root.decl)
    (done : Returned p c.root args exterior later stop n) (pool : Pool) :
    (∃ xs, Opened tags pool.ty m pool.id xs) ↔ ∃ ys, Opened later pool.ty n pool.id ys := by
  obtain ⟨ok,slots,_,output,rights⟩ := done.result
  have entered := borrowed.count (argsOnly typed.arity) pool
  have free := (law.locals ⟨⟨_,c.included,c.resolved⟩,c.local_⟩).exit output
  rw [← initial.1.owns, ← rights.owns, plus, plus, entered, borrowed.count free]

theorem Certificate.noFresh (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m exterior) (borrowed : BorrowsOnly c.root.decl)
    (world : Valid p.records tags m) (done : Returned p c.root args exterior later stop n)
    (fresh : m.nextArena ≤ i) : n.arenas[i]? = none := by
  cases found : n.arenas[i]?
  · rfl
  rename_i xs
  obtain ⟨_,old⟩ := (law.samePools typed initial borrowed done ⟨i,later i⟩).mpr ⟨xs,found,rfl⟩
  have exists_ := (world i _ old.arena).1
  omega

theorem initialClosed (typed : Inputs rs d args) (empty : Linear.Closed m) (params : arguments d = []) :
    Initial tags d args m nothing := by
  unfold Initial
  rw [noArgs (argsOnly typed.arity) params,plus_nothing]
  have no (p) : cells tags m p = none := by simp [cells,empty _]
  exact ⟨⟨rfl,by simp [no,presence,nothing],by simp [nothing],by simp [no,reservations,nothing]⟩,
    fun _ _ => ⟨rfl,fun _ => rfl⟩⟩

/-- No pool crosses a public frame with no owner parameter. An initially
    closed set of arenas is therefore closed on every completed exit. -/
theorem Completed.closed (done : Completed p c.root args exterior tags m stop n) (law : Certificate c)
    (typed : Inputs p.records c.root.decl args) (initial : Initial tags c.root.decl args m exterior)
    (borrowed : BorrowsOnly c.root.decl) (empty : Linear.Closed m) :
    Linear.Closed n ∧ Ownership.Balance (fun a => a.frame args) m (remaining (.stop stop n)) n := by
  obtain ⟨later,_,returned⟩ := done.result
  have closed : Linear.Closed n := by
    intro i
    cases hit : n.arenas[i]?
    · rfl
    rename_i xs
    obtain ⟨_,h⟩ := (law.samePools typed initial borrowed returned ⟨i,later i⟩).mpr ⟨xs,hit,rfl⟩
    have lookup := h.arena
    rw [empty i] at lookup
    contradiction
  exact ⟨closed,empty.balanced closed done.balance⟩

/-- No arena owner crosses this particular declared exit. -/
def NoPoolExit (d : Proc) (tag : Bool) :=
  ∀ j : Fin d.args.length, role d j = some .pool → d.liveOnExit tag d.args[j] = false
instance : Decidable (NoPoolExit d tag) := by unfold NoPoolExit; infer_instance

theorem NoPoolExit.count (mask : NoPoolExit d tag) (free : NoLocals d slots)
    (out : Outputs rs d args tag slots) (pool : Pool) : Scoped.count d slots (.owner pool) = 0 := by
  rw [noLocals free]
  apply weight.zero
  intro i member
  have bound : i < d.args.length := of_decide_eq_true (List.mem_filter.mp member).2
  have no : credit d slots i ≠ some (.owner pool) := by
    intro issued
    obtain ⟨role_,_,held⟩ := ownerType issued
    have gone := out.returned.present i _ (getElem?_pos d.args i bound)
    have expected := mask ⟨i,bound⟩ role_
    change d.liveOnExit tag d.args[i] = false at expected
    rw [expected,←CallInventory.value_eq_join] at gone
    cases cell : slots[i]! <;> simp_all
  simp [cost,unit,no]

theorem Certificate.consumed {tag : Bool} (law : Certificate c) (initial : Initial tags c.root.decl args m exterior)
    (world : Valid p.records tags m) (grown : Extends m tags n later) (pool : Pool)
    (taken : 0 < count c.root.decl args (.owner pool)) (out : Returned p c.root args exterior later (.returned tag slots) n)
    (mask : NoPoolExit c.root.decl tag) : n.arenas[pool.id]? = none := by
  have single := initial.1.unique pool
  unfold plus at single
  have zero : exterior (.owner pool) = 0 := by omega
  obtain ⟨_,opened⟩ := (initial.1.owns pool).mp (by unfold plus; omega)
  obtain ⟨_,_,same,ret,rights⟩ := out.result
  cases same
  have free := (law.locals ⟨⟨_,c.included,c.resolved⟩,c.local_⟩).exit ret
  have absent := mask.count free ret pool
  cases read : n.arenas[pool.id]?
  · rfl
  rename_i ys
  have found : Opened later pool.ty n pool.id ys := ⟨read,(grown.opened world opened).tag⟩
  have owner := (rights.owns pool).mpr ⟨_,found⟩
  simp [plus,zero,absent] at owner

end Vive.Core.Reference.Ownership.Arena.Scoped
