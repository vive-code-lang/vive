import Vive.Values.Optimize.WordCircuit.Execute
import Init.Data.BitVec.Lemmas

namespace Vive.Values.WordCircuit

/-- A successful comparison preserves every word in the view under every
    interpretation of the graph's lanes, including the unchanged words. -/
theorem agrees_memory {actual expected : Array Word} (h : agrees actual expected = true)
    (denote : Lane → UInt32) :
    (actual.map Word.low).map denote = (expected.map Word.low).map denote := by
  have same := (Bool.and_eq_true_iff.mp h).2
  exact congrArg (fun lanes : Array Lane => lanes.map denote) (of_decide_eq_true same)

/-- Upper bits cannot affect the low lane of addition or a bitwise operation.
    The full-width source may wrap in either case. -/
theorem low_operations (x y : BitVec 64) :
    (x+y).setWidth 32 = x.setWidth 32 + y.setWidth 32 ∧
    (x ^^^ y).setWidth 32 = x.setWidth 32 ^^^ y.setWidth 32 ∧
    (x &&& y).setWidth 32 = x.setWidth 32 &&& y.setWidth 32 ∧
    (x ||| y).setWidth 32 = x.setWidth 32 ||| y.setWidth 32 :=
  ⟨BitVec.setWidth_add x y (by decide), BitVec.setWidth_xor, BitVec.setWidth_and, BitVec.setWidth_or⟩

/-- A left shift needs only the low input lane. A right shift uses that lane
    alone when the input is known to be zero-extended. The amount is the six
    low count bits used by a Vive word shift. -/
theorem low_shifts (x : BitVec 64) (lane : BitVec 32) (count : BitVec 6) :
    (x <<< count.toNat).setWidth 32 = x.setWidth 32 <<< count.toNat ∧
    ((lane.setWidth 64) >>> count.toNat).setWidth 32 = lane >>> count.toNat := by
  constructor
  · exact BitVec.setWidth_shiftLeft_of_le (by decide)
  · calc
      _ = ((lane >>> count.toNat).setWidth 64).setWidth 32 :=
        congrArg (fun t : BitVec 64 => t.setWidth 32)
          (BitVec.setWidth_ushiftRight (x := lane) (i := 64) (y := count.toNat) (by decide)).symm
      _ = (lane >>> count.toNat).setWidth 32 := BitVec.setWidth_setWidth_of_le _ (by decide)
      _ = _ := BitVec.setWidth_eq _

/-- Checked subviews and their constant offsets address complete words in the
    declared root prefix. -/
theorem cell_in_prefix (start size index cells : Nat) (inside : start+size ≤ 4*cells)
    (covers : index+4 ≤ size) : (start+index)/4 < cells := by omega

end Vive.Values.WordCircuit

namespace Vive.Std.Sha256

private theorem choose_bit (e f g : Bool) : (((f ^^ g) && e) ^^ g) = ((e && f) ^^ ((!e) && g)) := by
  cases e <;> cases f <;> cases g <;> rfl

private theorem majority_bit (a b c : Bool) :
    (((a ^^ b) && c) ^^ (a && b)) = (((a && b) ^^ (a && c)) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- These forms use only XOR and AND. They are the SHA round's choose and
    majority functions for every possible input bit. -/
theorem boolean_round (a b c e f g : BitVec 32) :
    (((f ^^^ g) &&& e) ^^^ g) = ((e &&& f) ^^^ ((~~~e) &&& g)) ∧
    ((((a ^^^ b) &&& c) ^^^ (a &&& b))) = ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) := by
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not] using
      choose_bit e[i] f[i] g[i]
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [BitVec.getElem_xor, BitVec.getElem_and] using majority_bit a[i] b[i] c[i]

end Vive.Std.Sha256
