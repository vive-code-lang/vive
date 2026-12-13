-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Loans.Field

namespace Vive.Core.Reference.Interleaving

/-- Where the descriptor lies relative to the input. Cuts advance
    by whole rows. A field may itself contain rows with subfields. -/
inductive Coordinate where
  | start
  | aligned (stride : Nat)
  | field (stride : Nat) (area : FieldRange) (next : Coordinate)
  | unknown | empty
  deriving DecidableEq, Inhabited

namespace Coordinate

def valid (base : Nat) (v : ByteView) : Coordinate → Prop
  | .start => v.start = base
  | .aligned n => ∃ i, v.start = base + i*n
  | .field n r sub =>
    r.stop ≤ n ∧ ∃ i, base + i*n + r.start ≤ v.start ∧ v.start + v.length ≤ base + i*n + r.stop ∧
      valid (base + i*n + r.start) v sub
  | .unknown => True
  | .empty => ∀ r i, ¬covers v r i

def after : Coordinate → Coordinate → Coordinate
  | .start, next => next
  | .empty, _ | .aligned _, .empty | .field .., .empty | .unknown, .empty => .empty
  | .aligned n, .start => .aligned n
  | .aligned n, .aligned k => if k = n then .aligned k else .unknown
  | .aligned n, .field k r sub => if k = n then .field k r sub else .unknown
  | .field n r sub, step => .field n r (after sub step)
  | _,_ => .unknown

theorem follow {old next : Coordinate} (held : old.valid base v)
    (inside : ByteOrigin.Within v x) (formed : next.valid v.start x) :
    (old.after next).valid base x := by
  induction old generalizing base with
  | start => cases held; exact formed
  | field n r sub ih =>
    obtain ⟨room,i,lo,hi,rest⟩ := held
    cases next <;> first
      | exact formed
      | exact ⟨room,i,Nat.le_trans lo inside.lower,Nat.le_trans inside.upper hi,ih rest⟩
  | empty => exact fun r i hit => held r i (hit.inside inside)
  | unknown => cases next <;> first | exact True.intro | exact formed
  | aligned n =>
    obtain ⟨i,offset⟩ := held
    cases next with
    | start => exact ⟨i,formed.trans offset⟩
    | empty => exact formed
    | unknown => exact True.intro
    | aligned k =>
      by_cases e : k = n
      · cases e
        obtain ⟨j,eq⟩ := formed
        simp only [after,if_true,valid]
        exact ⟨i+j,by rw [eq,offset,Nat.add_mul,Nat.add_assoc]⟩
      · simp [after,e,valid]
    | field k r sub =>
      by_cases e : k = n
      · cases e
        obtain ⟨room,j,bounds⟩ := formed
        simp only [after,if_true,valid]
        exact ⟨room,i+j,by simpa [offset,Nat.add_mul,Nat.add_assoc] using bounds⟩
      · simp [after,e,valid]

def separate : Coordinate → Coordinate → Bool
  | .empty, _ | _, .empty => true
  | .field n x a, .field k y b => n == k && (x.apart y || (x.start == y.start && a.separate b))
  | _,_ => false

private theorem rowIndex {i n pos base : Nat} (lo : base + i*n ≤ pos) (hi : pos < base + i*n + n) :
    (pos-base)/n = i := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)

theorem apart {left right : Coordinate} (sep : left.separate right) (l : left.valid base v)
    (r : right.valid base w) (x : covers v bank pos) (y : covers w bank pos) : False := by
  induction left generalizing base right with
  | empty => exact l _ _ x
  | field n a sub ih =>
    cases right <;> try contradiction
    case empty => exact r _ _ y
    obtain ⟨same,split⟩ := Bool.and_eq_true_iff.mp sep
    cases eq_of_beq same
    obtain ⟨ra,i,loa,hia,lsub⟩ := l
    obtain ⟨rb,j,lob,hib,rsub⟩ := r
    unfold covers at x y
    rcases Bool.or_eq_true_iff.mp split with disjoint | inner
    · have no := FieldRange.disjoint ra rb disjoint i j
      omega
    obtain ⟨origin,fields⟩ := Bool.and_eq_true_iff.mp inner
    have row (k : Nat) (lo : base+k*n ≤ pos) (hi : pos < base+k*n+n) := rowIndex lo hi
    have same := (row i (by omega) (by omega)).symm.trans (row j (by omega) (by omega))
    rw [same,eq_of_beq origin] at lsub
    exact ih fields lsub rsub
  | start | unknown | aligned => cases right <;> first | contradiction | exact r _ _ y

def ofOp : Op → Coordinate
  | .object (.project _ _ _ pr) => .field pr.parent.layout.size pr.range .start
  | .object (.view _ _ x _ o) => if x = .lit 0 then .start else .aligned o.parentStride
  | _ => .unknown

theorem opened (read : readArg s x = .ok first)
    (advance : v.start = base ∨ v.start = base + first.toNat * o.parentStride) :
    (ofOp (.object (.view d i x len o))).valid base v := by
  dsimp only [ofOp]
  split
  · rename_i zero
    cases zero
    cases Except.ok.inj read.symm
    simpa [valid] using advance
  · rcases advance with zero | moved
    · exact ⟨0,by simpa using zero⟩
    · exact ⟨first.toNat,moved⟩

end Coordinate
end Vive.Core.Reference.Interleaving
