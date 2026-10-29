import Vive.Values.Optimize.WordCircuit.Execute
import Init.Data.BitVec.Lemmas
import Std.Data.HashMap.Lemmas

namespace Vive.Values.WordCircuit

instance : LawfulBEq Gate where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

instance : LawfulBEq Lane where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Lane.literal (eq_of_beq h)
    · contradiction
    · contradiction
    · exact congrArg Lane.node (eq_of_beq h)
  rfl := by
    intro a; cases a with
    | literal n => exact beq_self_eq_true n
    | node i => exact beq_self_eq_true i

instance : LawfulBEq Node where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Node.input (eq_of_beq h)
    · contradiction
    · contradiction
    case gate.gate op l r op' l' r' =>
      change (_ && (_ && _)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
  rfl := by
    intro a; cases a with
    | input i => exact beq_self_eq_true i
    | gate op l r =>
      change (_ && (_ && _)) = true
      simp

/-- Every lookup resolves to the same structured expression in the node array. -/
def Graph.Indexed (g : Graph) : Prop :=
  ∀ {n : Node} {i : Nat}, g.ids[n]? = some i → g.nodes[i]? = some n

theorem indexed_empty : Graph.Indexed {} := by
  intro n i h
  simp at h

/-- The assigned node is precisely the requested expression, and no existing
    expression changes identity during interning. -/
theorem intern_indexed {g : Graph} {n : Node} (h : g.Indexed) :
    ∃ i g', (intern n).run g = some (.node i,g') ∧
      g'.nodes[i]? = some n ∧ g'.Indexed ∧
      ∀ j, j < g.nodes.size → g'.nodes[j]? = g.nodes[j]? := by
  cases found : g.ids[n]? with
  | some i =>
    refine ⟨i,g,?_,h found,h,fun _ _ => rfl⟩
    simp [intern, StateT.run, modifyGetThe, MonadStateOf.modifyGet, StateT.modifyGet, found]
  | none =>
    let next : Graph := ⟨g.nodes.push n,g.ids.insert n g.nodes.size⟩
    refine ⟨g.nodes.size,next,?_,Array.getElem?_push_size,?_,?_⟩
    · simp [intern, StateT.run, modifyGetThe, MonadStateOf.modifyGet, StateT.modifyGet, found, next]
    · intro key j entry
      change (g.ids.insert n g.nodes.size)[key]? = some j at entry
      rw [Std.HashMap.getElem?_insert] at entry
      split at entry
      next eq =>
        have keyEq := eq_of_beq eq
        subst key
        cases entry
        exact Array.getElem?_push_size
      next ne =>
        have old := h entry
        have inside := (Array.getElem?_eq_some_iff.mp old).choose
        change (g.nodes.push n)[j]? = some key
        rw [Array.getElem?_push, if_neg (Nat.ne_of_lt inside)]
        exact old
    · intro j hj
      change (g.nodes.push n)[j]? = g.nodes[j]?
      rw [Array.getElem?_push, if_neg (Nat.ne_of_lt hj)]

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

namespace Vive.Std.Sha1

/-- At round `t`, the ring represents the previous sixteen words of the
    unbounded message schedule. This names exactly the slots the checked
    compressor may still read. -/
def Recent [Inhabited α] (ring : Array α) (schedule : Nat → α) (t : Nat) : Prop :=
  ∀ j, t - 16 ≤ j → j < t → ring[j%16]! = schedule j

theorem schedule_reads [Inhabited α] {ring : Array α} {schedule : Nat → α} {t : Nat}
    (full : 16 ≤ t) (recent : Recent ring schedule t) :
    ring[t%16]! = schedule (t-16) ∧ ring[(t-3)%16]! = schedule (t-3) ∧
    ring[(t-8)%16]! = schedule (t-8) ∧ ring[(t-14)%16]! = schedule (t-14) := by
  have h : (t-16)%16 = t%16 := by omega
  exact ⟨h ▸ recent (t-16) (by omega) (by omega), recent _ (by omega) (by omega),
    recent _ (by omega) (by omega), recent _ (by omega) (by omega)⟩

/-- Writing the new schedule word overwrites the oldest entry and preserves
    the other fifteen, including the ring exposed after the last round. -/
theorem advance_ring [Inhabited α] {ring : Array α} {schedule : Nat → α} {t : Nat}
    (size : ring.size = 16) (full : 16 ≤ t) (recent : Recent ring schedule t) :
    Recent (ring.set! (t%16) (schedule t)) schedule (t+1) := by
  intro j lower upper
  have bounded : j%16 < ring.size := by omega
  have updated : j%16 < (ring.set! (t%16) (schedule t)).size := by simpa using bounded
  rw [getElem!_pos (ring.set! (t%16) (schedule t)) (j%16) updated]
  by_cases last : j = t
  · subst j
    simp
  · have distinct : t%16 ≠ j%16 := by omega
    have kept : (ring.set! (t%16) (schedule t))[j%16]'updated = ring[j%16]'bounded :=
      Array.getElem_setIfInBounds_ne bounded distinct
    exact kept.trans ((getElem!_pos ring (j%16) bounded).symm.trans (recent j (by omega) (by omega)))

end Vive.Std.Sha1
