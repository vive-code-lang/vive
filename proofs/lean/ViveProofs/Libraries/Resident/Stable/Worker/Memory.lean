-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Scratch

def permits (pol : RunPolicy) (m : Memory) (n : Nat) :=
  m.held+n ≤ pol.maxElements ∧ pol.denyAttempt ≠ some m.attempts

def grant (m : Memory) (n : Nat) : Memory :=
  { m with attempts := m.attempts+1, owners := m.owners+1, held := m.held+n }

def deny (m : Memory) : Memory := { m with attempts := m.attempts+1 }

def fresh (m : Memory) (n : Nat) : Indices := ⟨m.owners,Array.replicate n 0⟩

@[simp] theorem size_fresh : (fresh m n).size = n := by simp [fresh,Indices.size]

def retire (xs : Indices) (m : Memory) : Memory :=
  { m with held := m.held-xs.size, released := m.released.push xs.id_ }

inductive Path where
  | direct
  | small
  | firstRefusal
  | secondRefusal
  | planned (reverse_ : Bool)

def Path.fallback : Path → Bool
  | .direct | .planned _ => false
  | .small | .firstRefusal | .secondRefusal => true

def Path.possible (m : Memory) (pol : RunPolicy) (n : Nat) : Path → Prop
  | .direct => True
  | .small => n ≤ 16
  | .firstRefusal => 16 < n ∧ ¬permits pol m n
  | .secondRefusal => 16 < n ∧ permits pol m n ∧ ¬permits pol (grant m n) n
  | .planned _ => 16 < n ∧ permits pol m n ∧ permits pol (grant m n) n

/-- Public scratch accounting after retirement. Only the attempt,
    owner and release counters change. -/
def Path.after (m : Memory) : Path → Memory
  | .direct | .small => m
  | .firstRefusal => deny m
  | .secondRefusal => { m with attempts := m.attempts+2, owners := m.owners+1, released := m.released.push m.owners }
  | .planned rev =>
    let a := m.owners
    let b := a+1
    { m with attempts := m.attempts+2, owners := a+2,
             released := if rev then (m.released.push b).push a else (m.released.push a).push b }

theorem retire_one : retire (fresh m n) (deny (grant m n)) = Path.secondRefusal.after m := by
  simp [retire,fresh,Indices.size,deny,grant,Path.after]

theorem retire_two (slots : IndexPlan.Matches (fresh m n) (fresh (grant m n) n) a b) :
    ∃ rev, retire b (retire a (grant (grant m n) n)) = (Path.planned rev).after m := by
  rcases slots with ⟨x,y⟩ | ⟨x,y⟩
  · refine ⟨false,?_⟩
    unfold retire
    rw [x.size,y.size,x.id_,y.id_,size_fresh,size_fresh]
    simp [grant,fresh,Path.after]
  · refine ⟨true,?_⟩
    unfold retire
    rw [x.size,y.size,x.id_,y.id_,size_fresh,size_fresh]
    simp [grant,fresh,Path.after]

theorem allocate (site : q.code[pc]? = some (.step (.alloc dst count) y z))
    (read : readArg (packed r s) count = .ok n.toUInt64) (pos : 0 < n) (fit : n < UInt64.size)
    (yes : permits pol m n → At p pol q r y (grant m n) (Bank.set s dst (fresh m n).slot) P)
    (no : ¬permits pol m n → At p pol q r z (deny m) s P) : At p pol q r pc m s P := by
  have nz : n ≠ 0 := by omega
  by_cases allowed : permits pol m n
  · refine At.advance site (ok := true) ?_ (yes allowed)
    simp [runOp,read,UInt64.toNat_ofNat_of_lt' fit,newOwner,Reference.request,nz,allowed.1,allowed.2,
      grant,fresh,Indices.slot,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · refine At.advance site (ok := false) ?_ (no allowed)
    have bad : (decide (m.held+n ≤ pol.maxElements) && pol.denyAttempt != some m.attempts) = false := by
      by_cases fits : m.held+n ≤ pol.maxElements
      · have eq : pol.denyAttempt = some m.attempts := by
          by_cases eq : pol.denyAttempt = some m.attempts
          · exact eq
          · exact (allowed ⟨fits,eq⟩).elim
        simp [eq]
      · simp [fits]
    simp [runOp,read,UInt64.toNat_ofNat_of_lt' fit,newOwner,Reference.request,nz,bad,deny,
      bind,pure,Except.bind,Except.pure]

theorem drop (site : q.code[pc]? = some (.step (.drop idx) y z))
    (xs : Indices) (read : liveAt (packed r s) idx = .ok (.owner xs.id_ xs.table))
    (next : At p pol q r y (retire xs m) (Bank.set s idx none) P) : At p pol q r pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,read,release,retire,Indices.size,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

end Scratch

end ViveProofs.Libraries.Resident.Stable
