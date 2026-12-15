-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.BytePredicateRun

namespace Vive.Core.BytePredicates

def Test.accepts (t : Test) (bound : UInt64) (byte : UInt8) : Bool :=
  t.acceptsWord bound byte.toUInt64

theorem Test.ascii_accepts (t : Test) (ascii : t.isAscii = true) :
    t.accepts 128 byte = decide (byte.toUInt64 < 128) := by
  cases cmp : t.cmp <;> simp [isAscii,cmp] at ascii
  obtain ⟨⟨left,yes⟩,_⟩ := ascii
  simp [accepts,ByteScan.Test.acceptsWord,cmp,left,yes,IR.Cmp.eval]

@[simp] theorem Test.flip_bound (t : Test) : t.flip.bound = t.bound := rfl

theorem Test.accepts_flip (t : Test) (key : UInt64) (byte : UInt8) :
    t.flip.accepts key byte = !t.accepts key byte := by
  let result := if t.byteOnLeft then t.cmp.eval byte.toUInt64 key else t.cmp.eval key byte.toUInt64
  change (result == !t.onTrue) = !(result == t.onTrue)
  cases result <;> cases t.onTrue <;> decide

def Predicate.accepts (read : Arg → UInt64) (byte : UInt8) (p : Predicate) : Bool :=
  p.choices.foldr (fun (test,pass) rest => if test.accepts (read test.bound) byte then pass else rest)
    (p.last.accepts (read p.last.bound) byte)

theorem Predicate.accepts_negate (p : Predicate) (read : Arg → UInt64) (byte : UInt8) :
    p.negate.accepts read byte = !p.accepts read byte := by
  rcases p with ⟨choices,last⟩
  induction choices with
  | nil => exact Test.accepts_flip last _ _
  | cons c rest ih =>
    cases c
    simp only [negate,accepts,List.map_cons,List.foldr_cons] at *
    split <;> simp_all

/-- A block's combined rejection bits are clear exactly when every byte passes. -/
theorem Predicate.fold_rejections (p : Predicate) (read : Arg → UInt64) (bytes : List UInt8) (seed : Bool) :
    bytes.foldl (fun mask b => mask || p.negate.accepts read b) seed =
      (seed || !(bytes.all (p.accepts read))) := by
  induction bytes generalizing seed with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons,List.all_cons]
    rw [ih]
    simp [accepts_negate,Bool.not_and,Bool.or_assoc]

theorem Predicate.key_eq (read : Arg → UInt64) (p : Predicate) (byte : UInt8)
    (uniform : p.key? = some (bound,eq)) : p.accepts read byte = ((byte.toUInt64 == read bound) == eq) := by
  obtain ⟨choices,t⟩ := p
  cases choices with
  | cons => simp [key?] at uniform
  | nil =>
    rcases t with ⟨cmp,x,side,yes⟩
    cases cmp <;> simp [key?] at uniform
    obtain ⟨rfl,rfl⟩ := uniform
    cases side <;> simp [accepts,Test.accepts,ByteScan.Test.acceptsWord,IR.Cmp.eval,BEq.comm]

theorem Plan.byteRun_iff (s : Plan) :
    s.byteRun? (some loop) = some (bound,miss) ↔
      s.predicate.key? = some bound ∧ s.lastReject = miss ∧ loop.contains s.lastReject = false := by
  cases key : s.predicate.key? <;> cases exit : loop.contains s.lastReject <;>
    simp [byteRun?,key,exit,guard,failure]

theorem Plan.keeps_operand (s : Plan) (operand : a ∈ s.limit :: s.predicate.bounds)
    (written : i = s.cursor ∨ i = s.value) : a ≠ .reg i := by
  have keeps := List.all_eq_true.mp s.unchanged a operand
  simp only [Bool.and_eq_true] at keeps
  rcases written with rfl | rfl
  · simpa using keeps.1
  · simpa using keeps.2

theorem Plan.terminal_preserves (s : Plan) (terminal : s.terminal p observed reject = true) (read : i ∈ observed) :
    i ≠ s.cursor ∧ i ≠ s.value := by
  simp only [Plan.terminal,Bool.and_eq_true,Bool.not_eq_true'] at terminal
  have live : observed.contains i = true := List.contains_iff_mem.mpr read
  constructor <;> intro same <;> subst i
  · exact Bool.false_ne_true (terminal.1.1.symm.trans live)
  · exact Bool.false_ne_true (terminal.1.2.symm.trans live)

inductive Result where
  | complete (cursor : Nat) (last : UInt64)
  | mismatch (cursor : Nat) (value : UInt8)
  deriving DecidableEq

/-- The source updates the loaded word before testing it, and advances only
    after acceptance. A short input can therefore expose the last match. -/
def walk (predicate : Predicate) (read : Arg → UInt64) (start : Nat) (previous : UInt64) : List UInt8 → Result
  | [] => .complete start previous
  | byte :: rest => if predicate.accepts read byte then walk predicate read (start+1) byte.toUInt64 rest else .mismatch start byte

/-- After skipping a fitted accepted prefix the scalar continuation receives
    the same cursor and loaded word, regardless of how it routes a mismatch. -/
theorem resume (predicate : Predicate) (read : Arg → UInt64) (earlier : List UInt8)
    (all : earlier.all (predicate.accepts read) = true) :
    walk predicate read start previous (earlier ++ rest) =
      walk predicate read (start + earlier.length) ((earlier.getLast?.map UInt8.toUInt64).getD previous) rest := by
  induction earlier generalizing start previous with
  | nil => simp
  | cons b tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp only [List.cons_append,walk,if_pos all.1,ih all.2]
    cases tail <;> simp [List.getLast?_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem matched (predicate : Predicate) (read : Arg → UInt64) (bytes : List UInt8) (all : bytes.all (predicate.accepts read) = true) :
    walk predicate read start previous bytes =
      .complete (start+bytes.length) ((bytes.getLast?.map UInt8.toUInt64).getD previous) := by
  simpa [walk] using resume predicate read bytes all (rest := []) (start := start) (previous := previous)

theorem first_mismatch (predicate : Predicate) (read : Arg → UInt64) (earlier : List UInt8)
    (all : earlier.all (predicate.accepts read) = true) (miss : predicate.accepts read byte = false) :
    walk predicate read start previous (earlier ++ byte :: tail) = .mismatch (start+earlier.length) byte := by
  rw [resume predicate read earlier all]
  simp [walk,miss]

/-- Whole matching blocks and the matching part of the next block contribute
    exactly their lengths to the original first-mismatch position. -/
theorem grouped_mismatch (predicate : Predicate) (read : Arg → UInt64) (blocks : List (List UInt8)) (part : List UInt8)
    (good : ∀ xs ∈ blocks, xs.all (predicate.accepts read) = true) (last : part.all (predicate.accepts read) = true) (miss : predicate.accepts read byte = false) :
    walk predicate read start previous (blocks.flatten ++ part ++ byte :: tail) =
      .mismatch (start + blocks.flatten.length + part.length) byte := by
  have flat : blocks.flatten.all (predicate.accepts read) = true := by
    apply List.all_eq_true.mpr
    intro b present
    obtain ⟨xs,member,inside⟩ := List.mem_flatten.mp present
    exact List.all_eq_true.mp (good xs member) b inside
  have all : (blocks.flatten ++ part).all (predicate.accepts read) = true := by simp [List.all_append,flat,last]
  simpa [Nat.add_assoc] using first_mismatch predicate read (blocks.flatten ++ part) all miss (start := start) (previous := previous) (tail := tail)

end Vive.Core.BytePredicates

namespace Vive.Core.BytePredicateRun

private theorem append_eq {a c : BitVec n} {b d : BitVec m} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD (m+i)) h
      have high : ¬ m+i < m := by omega
      have offset : m+i-m = i := by omega
      simpa only [BitVec.getLsbD_append,if_neg high,offset] using bits
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD i) h
      simpa [BitVec.getLsbD_append, hi] using bits
  · rintro ⟨rfl,rfl⟩
    rfl

theorem masked_append (a k x : BitVec n) (b l y : BitVec m) :
    (((a ++ b) &&& (k ++ l)) == (x ++ y)) =
      (((a &&& k) == x) && ((b &&& l) == y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.and_append,beq_iff_eq,append_eq,Bool.and_eq_true]

/-- A packed comparison holds exactly when every byte takes the continuation.
    The equivalence holds for either ordering of the bytes in a native word. -/
theorem block_exact (m : Certificate t) (a b c d e f g h : BitVec 8) :
    (((word a b c d e f g h &&& broadcast m.bits) == broadcast m.value)) =
      (t.accepts a && t.accepts b && t.accepts c && t.accepts d &&
       t.accepts e && t.accepts f && t.accepts g && t.accepts h) := by
  simp only [← m.exact,Mask.accepts,broadcast,word]
  repeat rw [masked_append]

/-- Combining the differences of independent words preserves the exact test on
    each word. This lets the native compiler vectorize the fixed-size group. -/
theorem group_accepts (mask value : BitVec 64) (words : List (BitVec 64)) :
    words.foldr (fun w rest => ((w &&& mask) ^^^ value) ||| rest) 0 = 0 ↔
      ∀ w ∈ words, w &&& mask = value := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    simp [BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
    intro _
    exact ih

end Vive.Core.BytePredicateRun
