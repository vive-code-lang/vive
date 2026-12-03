-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Execution
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

section

/-- Interpretation of the object storage of a borrowed view. The predicate
    'ready' can include conditions on the surrounding storage. -/
structure View (α : Type) where
  handle : ByteView
  base : Nat
  n : Nat
  limit : n + base < UInt64.size
  order : Order α
  read : Memory → Sequence α
  ready : Memory → Prop
  mayRefuse : Prop

abbrev View.pos (v : View α) (i : Nat) := i + v.base

theorem View.sized (v : View α) : v.n < UInt64.size := by have := v.limit; omega

theorem View.index (v : View α) (i : Nat) :
    (v.pos 0).toUInt64 + i.toUInt64 = (v.pos i).toUInt64 := by simp [pos,UInt64.add_comm]

theorem View.distance (v : View α) (i : Nat) :
    (v.pos i).toUInt64 - (v.pos 0).toUInt64 = i.toUInt64 := by simp [pos]

theorem View.after (v : View α) (i : Nat) : (v.pos i).toUInt64 + 1 = (v.pos (i+1)).toUInt64 := by
  rw [inc,show v.pos i+1 = v.pos (i+1) by unfold pos; omega]

theorem View.prior (v : View α) (i : Nat) : (v.pos (i+1)).toUInt64 - 1 = (v.pos i).toUInt64 := by
  rw [show v.pos (i+1) = v.pos i+1 by unfold pos; omega,dec]

theorem View.bound (v : View α) (h : i ≤ v.n) : v.pos i < UInt64.size := by
  unfold pos; have := v.limit; omega
abbrev View.slot (v : View α) : Option Value := some (.byteView v.handle)
abbrev reg (i : Nat) := word i.toUInt64

def View.swapArgs (v : View α) (i j : Nat) : Slots := #[v.slot,reg (v.pos i),reg (v.pos j)]
def View.cmpArgs (v : View α) (i j : Nat) (r : Option UInt64) : Slots :=
  #[v.slot,reg (v.pos i),reg (v.pos j),r.map Value.word]

/-- A three-way order has codes for less, equal and greater. Both
    non-strict inequalities hold in the equal case. -/
structure Three (o : Order α) (x y : α) (r : UInt64) : Prop where
  valid : r = 0 ∨ r = 1 ∨ r = 2
  left : r ≠ 2 → o.le x y
  right : r ≠ 0 → o.le y x

theorem Three.lower (cmp : Three o x y r) (lt : r = 0) : o.le x y := cmp.left (by rw [lt]; decide)

abbrev View.compared (v : View α) (m : Memory) (i j : Nat) (r : UInt64) :=
  Three v.order (v.read m i) (v.read m j) r

/-- Each helper is an actual call on the selected graph. Comparisons read
    only. A successful exchange interchanges precisely its two objects.
    Both helpers can report an ordinary refusal before changing memory. -/
structure Access (p : Checked) (pol : RunPolicy) (h : Helpers p) (v : View α) : Prop where
  cmp : ∀ m i j, v.ready m → i < v.n → j < v.n →
    ∃ fuel r, Returns p pol fuel (Machine.frame h.cmp.proc (v.cmpArgs i j none)) m r.isSome (v.cmpArgs i j r) m ∧
      match r with
      | none => v.mayRefuse
      | some a => v.compared m i j a
  swapAt : ∀ m i j, v.ready m → i < v.n → j < v.n →
    ∃ fuel ok t, Returns p pol fuel (Machine.frame h.swapAt.proc (v.swapArgs i j)) m ok (v.swapArgs i j) t ∧
      if ok then v.ready t ∧ v.read t = swap (v.read m) i j else t = m ∧ v.mayRefuse

variable {v : View α} {s : Bank}

theorem Access.compare (a : Access p pol h v)
    (site : q.code[pc]? = some (.step (.call h.cmp.name [] [x,y,z,d] []) yes no))
    (valid : v.ready m) (left : i < v.n) (right : j < v.n)
    (passed : ([x,y,z,d].map fun k => (packed n s)[k]!).toArray = v.cmpArgs i j none)
    (received : ∀ r, ([x,y,z,d].map fun k => (packed n (s.set d (r.map Value.word)))[k]!).toArray = v.cmpArgs i j r)
    (pass : ∀ r, v.compared m i j r → At p pol q n yes m (s.put d r) P)
    (fail : v.mayRefuse → At p pol q n no m (s.set d none) P) : At p pol q n pc m s P := by
  obtain ⟨fuel,r,ran,result⟩ := a.cmp m i j valid left right
  apply At.call h.cmp site (fun s => s.set d (r.map Value.word)) ran passed (by exact Nat.le_refl 4) (restore_set (by simp) (received r))
  cases r with
  | none => exact fail result
  | some r => exact pass r result

theorem Access.exchange (a : Access p pol h v)
    (site : q.code[pc]? = some (.step (.call h.swapAt.name [] [x,y,z] []) yes no))
    (valid : v.ready m) (left : i < v.n) (right : j < v.n)
    (passed : ([x,y,z].map fun k => (packed n s)[k]!).toArray = v.swapArgs i j)
    (pass : ∀ t, v.ready t → v.read t = swap (v.read m) i j → At p pol q n yes t s P)
    (fail : v.mayRefuse → At p pol q n no m s P) : At p pol q n pc m s P := by
  obtain ⟨fuel,ok,t,ran,result⟩ := a.swapAt m i j valid left right
  apply At.call h.swapAt site id ran passed (by exact Nat.le_refl 3) (restore_keep passed)
  cases ok with
  | false =>
    obtain ⟨rfl,allowed⟩ := result
    exact fail allowed
  | true => exact pass t result.1 result.2

def View.exit (v : View α) (fields : Slots) (rule : Bool → Sequence α → Prop) : Post := fun ok out m =>
  out = fields ∧ v.ready m ∧ (ok = false → v.mayRefuse) ∧ rule ok (v.read m)

theorem At.resume (target : Target p) (site : q.code[pc]? = some (.step (.call target.name [] args []) yes no))
    (worker : Produces p pol (Machine.frame target.proc fields) m (v.exit fields Q))
    (passed : (args.map fun i => (packed n s)[i]!).toArray = fields)
    (next : ∀ ok t, v.ready t → (ok = false → v.mayRefuse) → Q ok (v.read t) →
      At p pol q n (if ok then yes else no) t s P) : At p pol q n pc m s P := by
  obtain ⟨fuel,ok,out,t,ran,same,ready,allowed,rule⟩ := worker
  subst out
  exact At.call target site id ran passed (by simp [←passed]) (restore_keep passed) (next ok t ready allowed rule)

end

section

structure Band (v : View α) (lo hi : Nat) : Prop where
  order : lo ≤ hi
  limit : hi ≤ v.n

def Band.focus {v : View α} (part : Band v lo hi) (initial : Memory) : View α where
  handle := v.handle
  base := v.pos lo
  n := hi-lo
  limit := by have := part.order; have := part.limit; have := v.limit; unfold View.pos; omega
  order := v.order
  ready m := v.ready m ∧ Before (v.read m) (v.read initial) lo
  read m := shift (v.read m) lo
  mayRefuse := v.mayRefuse

variable {v : View α} (h : Band v lo hi)

theorem Band.first (ready : v.ready m) : (h.focus m).ready m := ⟨ready,.refl⟩

theorem Band.count : (h.focus initial).n + lo = hi := Nat.sub_add_cancel h.order

theorem Band.pos (k : Nat) : (h.focus initial).pos k = v.pos (k+lo) := by
  simp only [View.pos,focus,Nat.add_assoc]

theorem Band.start : (h.focus initial).pos 0 = v.pos lo := by rw [h.pos,Nat.zero_add]

theorem Band.stop : (h.focus initial).pos (h.focus initial).n = v.pos hi := by rw [h.pos,h.count]

theorem Band.abs (inside : i < (h.focus initial).n) : i+lo < v.n := by
  have n := h.count (initial := initial)
  have := h.limit
  omega

theorem Band.cmp (i j r) : (h.focus initial).cmpArgs i j r = v.cmpArgs (i+lo) (j+lo) r := by
  rw [View.cmpArgs,View.cmpArgs,h.pos,h.pos]
  rfl

theorem Band.swapArgs (i j) : (h.focus initial).swapArgs i j = v.swapArgs (i+lo) (j+lo) := by
  rw [View.swapArgs,View.swapArgs,h.pos,h.pos]
  rfl

theorem Band.access (a : Access p pol g v) : Access p pol g (h.focus initial) := by
  constructor
  · intro m i j ready left right
    obtain ⟨fuel,r,run_,result⟩ := a.cmp _ _ _ ready.1 (h.abs left) (h.abs right)
    refine ⟨fuel,r,?_,?_⟩
    · simpa only [h.cmp] using run_
    · cases r <;> exact result
  · intro m i j ready left right
    obtain ⟨fuel,ok,t,run_,result⟩ := a.swapAt _ _ _ ready.1 (h.abs left) (h.abs right)
    refine ⟨fuel,ok,t,?_,?_⟩
    · simpa only [h.swapArgs] using run_
    · cases ok with
      | false => exact result
      | true =>
        have front := ready.2.swap (i := i+lo) (j := j+lo) (by omega) (by omega)
        rw [←result.2] at front
        exact ⟨⟨result.1,front⟩,(congrArg (shift · lo) result.2).trans (shift_swap _ _ _ _)⟩

theorem Band.restore (valid : (h.focus initial).ready t)
    (changed : Moves (h.focus initial).n ((h.focus initial).read initial) ((h.focus initial).read t)) :
    Edits lo hi (v.read initial) (v.read t) := by
  have edit := Edits.lift changed (fun i small => (valid.2 i small).symm)
  simpa only [h.count] using edit

theorem Band.ordered (finished : Sorted v.order ((h.focus initial).read t) (h.focus initial).n) :
    OrderedRange v.order lo hi (v.read t) := by
  have done := OrderedRange.of_shift finished
  simpa only [h.count] using done

end

section

variable {s : Bank}

theorem View.span (v : View α) (fit : lo ≤ hi) :
    (v.pos hi).toUInt64 - (v.pos lo).toUInt64 = (hi-lo).toUInt64 := by
  rw [Library.word_sub (by unfold View.pos; omega)]
  congr 1
  unfold View.pos
  omega

theorem View.advance (v : View α) (lo n : Nat) :
    (v.pos lo).toUInt64 + n.toUInt64 = (v.pos (lo+n)).toUInt64 := by
  rw [add]
  congr 1
  unfold View.pos
  omega

theorem At.comparePos (v : View α) (site : q.code[pc]? = some (.step (.cmp .lt x y) yes no))
    (bound : i ≤ v.n) (lim : j ≤ v.n)
    (left : readArg (packed n s) x = .ok (v.pos i).toUInt64) (right : readArg (packed n s) y = .ok (v.pos j).toUInt64)
    (pass : i < j → At p pol q n yes m s P) (fail : ¬i < j → At p pol q n no m s P) : At p pol q n pc m s P := by
  apply lt site (v.bound bound) (v.bound lim) left right
  · intro h
    exact pass (by unfold View.pos at h; omega)
  · intro h
    exact fail (by unfold View.pos at h; omega)

theorem At.test (site : q.code[pc]? = some (.step op yes no)) (ok : Bool)
    (effect : runOp pol (packed n s) m op = .ok ⟨ok,packed n s,m⟩)
    (next : At p pol q n (if ok then yes else no) m s P) : At p pol q n pc m s P :=
  advance site effect next

theorem At.eq (site : q.code[pc]? = some (.step (.cmp .eq x (.lit k)) yes no)) (r : UInt64)
    (read : readArg (packed n s) x = .ok r)
    (pass : r = k → At p pol q n yes m s P) (fail : r ≠ k → At p pol q n no m s P) :
    At p pol q n pc m s P := by
  apply branch site (r = k) _ pass fail
  simp [runOp,read,bind,pure,Except.bind,Except.pure,IR.Cmp.eval,show readArg (packed n s) (.lit k) = .ok k from rfl]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Three.upper (cmp : Three o x y r) (gt : r = 2) : o.le y x := cmp.right (by rw [gt]; decide)

theorem Three.equal (cmp : Three o x y r) (eq : r = 1) : o.le x y ∧ o.le y x :=
  ⟨cmp.left (by rw [eq]; decide),cmp.right (by rw [eq]; decide)⟩

theorem At.selectEq (site : q.code[pc]? = some (.step (.select .eq dst x (.lit k) a b) next no))
    (r yesValue noValue : UInt64) (read : readArg (packed n s) x = .ok r)
    (takeYes : readArg (packed n s) a = .ok yesValue) (takeNo : readArg (packed n s) b = .ok noValue)
    (set : ∀ w, (packed n s).set! dst (word w) = packed n (s.put dst w))
    (pass : r = k → At p pol q n next m (s.put dst yesValue) P)
    (fail : r ≠ k → At p pol q n next m (s.put dst noValue) P) : At p pol q n pc m s P := by
  by_cases h : r = k
  · refine write site dst yesValue ?_ (pass h)
    simp [runOp,IR.Cmp.eval,read,h,takeYes,set,bind,pure,Except.bind,Except.pure,-Array.set!_eq_setIfInBounds,
      show readArg (packed n s) (.lit k) = .ok k from rfl]
  · refine write site dst noValue ?_ (fail h)
    simp [runOp,IR.Cmp.eval,read,h,takeNo,set,bind,pure,Except.bind,Except.pure,-Array.set!_eq_setIfInBounds,
      show readArg (packed n s) (.lit k) = .ok k from rfl]

end

end ViveProofs.Libraries.IndexedSort
