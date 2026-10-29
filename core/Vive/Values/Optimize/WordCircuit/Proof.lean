import Vive.Values.Optimize.WordCircuit.Execute
import Init.Data.BitVec.Lemmas
import Std.Data.HashMap.Lemmas
import Init.Data.List.Sort.Lemmas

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
  let ids := g.ids.insertIfNew n g.nodes.size
  cases found : g.ids[n]? with
  | some i =>
    let next : Graph := ⟨g.nodes,ids⟩
    have member : n ∈ g.ids := by
      rw [← isSome_getElem? g.ids n, found]
      rfl
    refine ⟨i,next,?_,h found,?_,fun _ _ => rfl⟩
    · simp [intern, StateT.run, modifyGetThe, MonadStateOf.modifyGet, StateT.modifyGet,
        next, ids, found]
    · intro key j entry
      change (g.ids.insertIfNew n g.nodes.size)[key]? = some j at entry
      exact h (by simpa [Std.HashMap.getElem?_insertIfNew, member] using entry)
  | none =>
    let next : Graph := ⟨g.nodes.push n,ids⟩
    have missing : n ∉ g.ids := (getElem?_eq_none_iff g.ids n).mp found
    refine ⟨g.nodes.size,next,?_,Array.getElem?_push_size,?_,?_⟩
    · simp [intern, StateT.run, modifyGetThe, MonadStateOf.modifyGet, StateT.modifyGet,
        next, ids, found]
    · intro key j entry
      change (g.ids.insertIfNew n g.nodes.size)[key]? = some j at entry
      rw [Std.HashMap.getElem?_insertIfNew] at entry
      simp only [missing, not_false_eq_true, and_true] at entry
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

namespace Vive.Values.WordCircuit.Normalize

theorem Decision.branch_eval (atom : Lane) (no yes : Decision) (value : Lane → Bool) :
    (Decision.branch atom no yes).eval value = (if value atom then yes.eval value else no.eval value) := by
  by_cases equal : no = yes
  · simp [Decision.branch, equal]
  · simp [Decision.branch, equal, Decision.eval]

theorem Decision.restrict_eval (tree : Decision) (x : Lane) (value : Lane → Bool) :
    (tree.restrict x (value x)).eval value = tree.eval value := by
  cases tree with
  | leaf b => rfl
  | test atom no yes =>
    by_cases h : atom = x
    · subst atom
      cases bit : value x <;> simp [Decision.restrict, Decision.eval, bit]
    · simp [Decision.restrict, h]

/-- Every successful cut represents the original pointwise Boolean operation
    under every assignment, including cuts with repeated or reordered atoms. -/
theorem Decision.combine_eval (op : Bool → Bool → Bool) (atoms : List Lane) (a b out : Decision)
    (value : Lane → Bool) (ok : Decision.combine op atoms a b = some out) :
    out.eval value = op (a.eval value) (b.eval value) := by
  induction atoms generalizing a b out with
  | nil =>
    cases a <;> cases b <;> simp [Decision.combine] at ok
    cases ok
    rfl
  | cons x xs ih =>
    cases noRun : Decision.combine op xs (a.restrict x false) (b.restrict x false) with
    | none => simp [Decision.combine, noRun] at ok
    | some no =>
      cases yesRun : Decision.combine op xs (a.restrict x true) (b.restrict x true) with
      | none => simp [Decision.combine, noRun, yesRun] at ok
      | some yes =>
        simp [Decision.combine, noRun, yesRun] at ok
        subst out
        rw [Decision.branch_eval]
        have ha := a.restrict_eval x value
        have hb := b.restrict_eval x value
        cases bit : value x
        · rw [bit] at ha hb
          simpa only [Decision.eval, bit, Bool.false_eq_true, ↓reduceIte, ha, hb] using
            ih (a.restrict x false) (b.restrict x false) no noRun
        · rw [bit] at ha hb
          simpa only [Decision.eval, bit, ↓reduceIte, ha, hb] using
            ih (a.restrict x true) (b.restrict x true) yes yesRun

/-- The emitted XOR/AND selection takes the appropriate child at each bit. -/
theorem select_bit (selector low high : BitVec 32) (i : Nat) (hi : i < 32) :
    (low ^^^ (selector &&& (high ^^^ low)))[i] =
      (if selector[i] then high[i] else low[i]) := by
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases selector[i] <;> cases low[i] <;> cases high[i] <;> rfl

theorem select_zero_low (selector high : BitVec 32) :
    0 ^^^ (selector &&& (high ^^^ 0)) = selector &&& high := by simp

theorem select_all_high (selector low : BitVec 32) :
    low ^^^ (selector &&& (BitVec.allOnes 32 ^^^ low)) = selector ||| low := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_allOnes]
  cases selector[i] <;> cases low[i] <;> rfl

def Decision.word (value : Lane → BitVec 32) : Decision → BitVec 32
  | .leaf b => if b then BitVec.allOnes 32 else 0
  | .test atom no yes =>
    let low := no.word value
    low ^^^ (value atom &&& (yes.word value ^^^ low))

theorem Decision.word_bit (tree : Decision) (value : Lane → BitVec 32) (i : Nat) (hi : i < 32) :
    (tree.word value)[i] = tree.eval (fun atom => (value atom)[i]) := by
  induction tree with
  | leaf b =>
    cases b
    · simp [Decision.word, Decision.eval]
    · exact BitVec.getElem_allOnes i hi
  | test atom no yes hn hy => simp only [Decision.word, select_bit, hn, hy, Decision.eval]

/-- A successful Boolean cut gives the original operation on every bit of
    arbitrary word-valued inputs. -/
theorem Decision.combine_word_bit (op : Bool → Bool → Bool) (atoms : List Lane)
    (a b out : Decision) (value : Lane → BitVec 32) (i : Nat) (hi : i < 32)
    (ok : Decision.combine op atoms a b = some out) :
    (out.word value)[i] = op (a.word value)[i] (b.word value)[i] := by
  simp only [Decision.word_bit]
  exact Decision.combine_eval op atoms a b out _ ok

def sum32 (value : Lane → UInt32) : List Lane → UInt32
  | [] => 0
  | x :: xs => value x + sum32 value xs

private theorem sum32_append (value : Lane → UInt32) (xs ys : List Lane) :
    sum32 value (xs++ys) = sum32 value xs + sum32 value ys := by
  induction xs with
  | nil => simp [sum32]
  | cons x xs ih => simp [sum32, ih, UInt32.add_assoc]

private theorem sum32_perm (value : Lane → UInt32) {xs ys : List Lane} (p : xs.Perm ys) :
    sum32 value xs = sum32 value ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun z => value x + z) ih
  | swap x y xs =>
    simp only [sum32, ← UInt32.add_assoc]
    rw [UInt32.add_comm (value y) (value x)]
  | trans _ _ a b => exact a.trans b

/-- Sorting the operands from adjacent additions preserves the low word,
    including repeated terms and modulo-32 overflow. -/
theorem ordered_sum (value : Lane → UInt32) (xs ys : List Lane) :
    sum32 value (ordered (xs++ys)) = sum32 value xs + sum32 value ys :=
  (sum32_perm value (List.mergeSort_perm (xs++ys) _)).trans (sum32_append value xs ys)

theorem foldl_sum (value : Lane → UInt32) (xs : List Lane) (start : UInt32) :
    xs.foldl (fun acc x => acc + value x) start = start + sum32 value xs := by
  induction xs generalizing start with
  | nil => simp [sum32]
  | cons x xs ih => simp [List.foldl, sum32, ih, UInt32.add_assoc]

/-- The left-to-right additions emitted for a sorted chain preserve both
    input sums, including when the machine word wraps. -/
theorem ordered_fold (value : Lane → UInt32) (xs ys : List Lane) :
    (ordered (xs++ys)).foldl (fun acc x => acc + value x) 0 = sum32 value xs + sum32 value ys := by
  rw [foldl_sum, UInt32.zero_add, ordered_sum]

end Vive.Values.WordCircuit.Normalize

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
