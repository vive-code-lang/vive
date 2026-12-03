-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Row

/-! Word writes and refinements of operands on each comparison edge.
    For an aliased divmod destination, the second write is visible. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference
open SSA.WordFacts (Known Matches binKnown divKnown)
open IR (WordRelation)
variable {s : Slots} {fs : Row} {a b : Arg} {x y : UInt64}

def restrict (row : Row) (r : WordRelation) (subject other : Arg) : Row :=
  match subject with
  | .lit _ => []
  | .reg i =>
    let k := bound row other
    if k.low == k.high then [(i,(bound row subject).refine r k.low)] else []

theorem restricted (p : Holds fs s) (rel : WordRelation) (a_ : readArg s a = .ok x) (b_ : readArg s b = .ok y)
    (test : rel.holds x.toNat y.toNat) : Holds (restrict fs rel a b) s := by
  cases a with
  | lit => exact empty _
  | reg i =>
    simp only [restrict]
    split
    · rename_i same
      have eq := SSA.WordFacts.exact_of_eq (p.read b_) (beq_iff_eq.mp same)
      rw [←eq]
      exact one (SSA.WordFacts.refine_ (p.read a_) rel test) (fun _ v => Except.ok.inj (v.symm.trans a_))
    · exact empty _

def select (row : Row) (c : Cmp) (a b l r : Arg) :=
  match choose row c a b with
  | some ok => bound row (if ok then l else r)
  | none => (bound row l).join (bound row r)

private theorem selected {c : Cmp} (h : Holds fs s) (a_ : readArg s a = .ok x) (b_ : readArg s b = .ok y)
    (got : readArg s (if c.eval x y then l else r) = .ok n) : Matches (select fs c a b l r) n := by
  unfold select
  cases use_ : choose fs c a b
  · cases left_ : c.eval x y <;> simp [left_] at got
    · exact SSA.WordFacts.joined_right (h.read got)
    · exact SSA.WordFacts.joined_left (h.read got)
  · rw [h.choose use_ a_ b_] at got
    exact h.read got

def learn (fs : Row) (op : Op) (ok : Bool) : Row :=
  let get := bound fs
  match op with
  | .set d a => [(d,get a)]
  | .bin f d a b => [(d,binKnown f (get a) (get b))]
  | .select c d a b l r => [(d,select fs c a b l r)]
  | .divmod q r a b =>
    if !ok then [] else
      let quotient := if q == r then [] else [(q,divKnown true (get a) (get b))]
      quotient ++ [(r,divKnown false (get a) (get b))]
  | .cmp c a b =>
    let rel := c.edge ok
    restrict fs rel a b ++ restrict fs rel.flip b a
  | _ => []

private theorem wrote {i : Nat} (v : UInt64) (h : readArg (s.set! i (some (.word x))) (.reg i) = .ok v) : v = x := by
  by_cases hi : i < s.size <;> simp_all [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,bind,Except.bind,pure,Except.pure]

private theorem learned_div (raw : runOp policy s m (.divmod q r a b) = .ok out) (h : Holds fs s) :
    Holds (learn fs (.divmod q r a b) out.ok) out.slots := by
  obtain ⟨x,l,next⟩ := Result.bind_ok raw
  obtain ⟨y,k,last_⟩ := Result.bind_ok next
  split at last_
  · cases last_; exact empty _
  rename_i nonzero
  have pos := UInt64.pos_iff_ne_zero.mpr (show y ≠ 0 by simpa using nonzero)
  let mid := s.set! q (some (.word (x/y)))
  let next := mid.set! r (some (.word (x%y)))
  have rem : Holds [(r,divKnown false (bound fs a) (bound fs b))] next :=
    one (SSA.WordFacts.divmod (h.read l) (h.read k) pos false) wrote
  cases last_
  simp only [learn,Bool.not_true,Bool.false_eq_true,if_false]
  apply Holds.append _ rem
  split
  · exact empty _
  rename_i sep
  have other : r ≠ q := by simpa [ne_comm] using sep
  refine one (SSA.WordFacts.divmod (h.read l) (h.read k) pos true) ?_
  intro v val
  apply wrote (s := s) (i := q) v
  change readArg ((s.set! q (some (.word (x/y)))).set! r (some (.word (x%y)))) (.reg q) = _ at val
  simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne other] using val

theorem learned (h : Holds fs s) (raw : runOp policy s m op = .ok out) : Holds (learn fs op out.ok) out.slots := by
  cases op <;> try exact empty _
  case divmod => exact learned_div raw h
  case set =>
    obtain ⟨_,v,done⟩ := Result.bind_ok raw
    cases done
    exact one (h.read v) wrote
  case bin f =>
    obtain ⟨_,l,next⟩ := Result.bind_ok raw
    obtain ⟨_,r,done⟩ := Result.bind_ok next
    cases done
    exact one (SSA.WordFacts.binary (h.read l) (h.read r) _) wrote
  case cmp c a b =>
    obtain ⟨x,l,next⟩ := Result.bind_ok raw
    obtain ⟨y,r,done⟩ := Result.bind_ok next
    cases done
    have rel := c.edge_sound x y
    exact (restricted h _ l r rel).append (restricted h _ r l (IR.WordRelation.flip_sound rel))
  case select =>
    obtain ⟨x,l,next⟩ := Result.bind_ok raw
    obtain ⟨y,r,after⟩ := Result.bind_ok next
    obtain ⟨v,t,done⟩ := Result.bind_ok after
    cases done
    exact one (selected h l r t) wrote

end Vive.Compiler.Optimization.Intervals
