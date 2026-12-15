-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Frame
import Vive.Core.StoredWord.Transfer
import Vive.Core.StoredWord.Scalar.Proof
import Vive.Core.IR.Comparison.Proof
import Vive.Core.Range.Observations
import Vive.Core.RangeReference
import Vive.Core.Reference.ObjectCodec.Numbers
import Vive.Core.CopyBytes.Fields

/-! The learned bound holds for the selected slot. Every slot outside
    the write footprint retains its old bound on either outcome. -/
namespace Vive.Core.StoredWord
open Reference

def Valid (facts : Frame) (s : Slots) :=
  ∀ i code, facts.get? i = some code → Range.word s i ≤ decode code

theorem Valid.unknown (s : Slots) (n : Nat) : Valid (.unknown n) s := by
  intro i code hit
  simp [Frame.get?] at hit
  rw [← hit.2]
  exact word_le_max _

theorem Valid.arg (valid : Valid facts s) (read : readArg s a = .ok x) :
    x.toNat ≤ Frame.upper facts a := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok x at read
    cases read
    exact Nat.le_refl _
  | reg i =>
    cases found : facts.get? i with
    | none => simpa [Frame.upper,found,decode] using word_le_max x
    | some cap => simpa [Frame.upper,found,Range.seen read] using valid i cap found

theorem binBound_sound {x y : UInt64} {fn : Bin}
    (hx : x.toNat ≤ Frame.upper facts a) (hy : y.toNat ≤ Frame.upper facts b)
    (left : ∀ k, a = .lit k → k = x) (right : ∀ k, b = .lit k → k = y) :
    (fn.eval x y).toNat ≤ binBound facts fn a b := by
  apply binaryUpper_sound hx hy
  · intro k same
    cases a with
    | reg => contradiction
    | lit j => cases Option.some.inj same; exact left _ rfl
  · intro k same
    cases b with
    | reg => contradiction
    | lit j => cases Option.some.inj same; exact right _ rfl

private theorem bin_bound (valid : Valid facts s) (ra : readArg s a = .ok x)
    (rb : readArg s b = .ok y) : (fn.eval x y).toNat ≤ binBound facts fn a b :=
  binBound_sound (valid.arg ra) (valid.arg rb)
    (fun _ e => by subst a; exact Except.ok.inj ra) (fun _ e => by subst b; exact Except.ok.inj rb)

/-- A successful cast to word preserves the nonnegative source value. -/
theorem word_cast_bound (src : IntRep) (hit : (IntOp.mk .cast src .word).eval x y = some w) :
    (w.toNat : Int) = src.decode x ∧ w.toNat ≤ src.upper.toNat := by
  have bound := Reference.ObjectCodec.decoded src x
  simp +decide [IntOp.eval,IntFn.checked] at hit
  obtain ⟨fits,rfl⟩ := hit
  simp only [IntDomain.contains,Bool.and_eq_true,decide_eq_true_eq] at fits
  rw [IntRep.decode_intWord _ _ fits]
  have := intWord_mod (src.decode x)
  change 0 ≤ src.decode x ∧ src.decode x ≤ 2^64 - 1 at fits
  omega

private theorem unsigned_transfer (fn : IntFn) (hf : fn matches .set | .cast | .bits)
    (src : IntRep) (hs : src.signed = false)
    (x y : UInt64) :
    (IntOp.mk fn src .word).eval x y = some (intWord (src.decode x)) ∧
      (intWord (src.decode x)).toNat ≤ src.upper.toNat := by
  have range := Reference.ObjectCodec.decoded src x
  have fit : IntDomain.word.rep.lower ≤ src.decode x ∧ src.decode x ≤ IntDomain.word.rep.upper := by
    have upper : src.upper ≤ IntDomain.word.rep.upper := by
      obtain ⟨s, w⟩ := src
      cases s <;> cases w <;> decide
    simpa [IntDomain.word, IntDomain.full, IntRep.lower, hs] using
      (And.intro range.1 (Int.le_trans range.2 upper))
  have accepts : IntDomain.word.contains (src.decode x) := by
    simpa [IntDomain.contains, IntDomain.word, IntDomain.full] using fit
  have lift := IntRep.decode_intWord _ _ fit
  constructor
  · cases fn <;> try contradiction
    all_goals simp +decide [IntOp.eval, accepts, lift]
  have := intWord_mod (src.decode x)
  simp [IntRep.lower, hs] at range
  omega

/-- Recover the exact write as well as the bound on the stored word. -/
theorem transfer_word (raw : runOp policy s m (.scalar d (.integer op a b)) = .ok out)
    (converted : op.transfersToWord out.ok) :
    ∃ w, out.slots = s.set! d (some (.word w)) ∧ w ≤ op.src.upper.toNat.toUInt64 := by
  have upper (src : IntRep) (w : UInt64) (bound : w.toNat ≤ src.upper.toNat) : w ≤ src.upper.toNat.toUInt64 := by
    rw [UInt64.le_iff_toNat_le]
    have fits : src.upper.toNat < 2 ^ 64 := by
      obtain ⟨sg,width⟩ := src
      cases sg <;> cases width <;> decide
    change _ ≤ src.upper.toNat % 2^64
    rwa [Nat.mod_eq_of_lt fits]
  obtain ⟨fn,src,dst⟩ := op
  simp [IntOp.transfersToWord] at converted
  obtain ⟨⟨hf,hs⟩,hd⟩ := converted
  subst dst
  obtain ⟨value,run,done⟩ := Result.bind_ok raw
  obtain ⟨x,_,run⟩ := Result.bind_ok run
  obtain ⟨y,_,run⟩ := Result.bind_ok run
  rcases hs with unsigned | ⟨ok,cast⟩
  · obtain ⟨result,bound⟩ := unsigned_transfer fn hf src unsigned x y
    simp [result, pure, Except.pure] at run
    subst value
    cases done
    exact ⟨_,rfl,upper _ _ bound⟩
  · have : fn = .cast := by cases fn <;> first | contradiction | rfl
    subst fn
    cases h : (IntOp.mk .cast src .word).eval x y <;> simp [h,pure,Except.pure] at run
    all_goals subst value; cases done
    · contradiction
    exact ⟨_,rfl,upper _ _ (word_cast_bound src h).2⟩

private theorem compareSmall {op : IntOp} (cmp : op.fn.compares) (word : op.dst = .word)
    (raw : runOp policy s m (.scalar d (.integer op a b)) = .ok out) :
    Range.word out.slots d ≤ 1 := by
  obtain ⟨v,computed,done⟩ := Result.bind_ok raw
  obtain ⟨x,_,rest⟩ := Result.bind_ok computed
  obtain ⟨y,_,value⟩ := Result.bind_ok rest
  have fits : op.eval x y = some 0 ∨ op.eval x y = some 1 := by
    obtain ⟨fn,src,dst⟩ := op
    change dst = .word at word
    subst dst
    cases fn <;> try contradiction
    all_goals dsimp only [IntOp.eval]; split <;> first | exact .inl rfl | exact .inr rfl
  rcases fits with h | h <;>
    simp [h,word,integerValue,show IntDomain.word ≠ .octet by decide,pure,Except.pure] at value
  all_goals subst v; cases done; exact Nat.le_trans (Range.set_word_le _ _) (by decide)

private theorem learned_sound (valid : Valid facts s) (raw : runOp policy s m op = .ok out)
    (chosen : learned facts op out.ok = some (slot,w)) : Range.word out.slots slot ≤ w := by
  cases op <;> try contradiction
  case cmp cmp a b =>
    obtain ⟨same,x,y,left,right,edge⟩ := Range.cmp_values raw
    cases a <;> cases b <;> simp [learned] at chosen
    case lit.reg k j =>
      obtain ⟨rfl,rfl⟩ := chosen
      change Except.ok k = Except.ok x at left
      cases left
      rw [same, Range.seen right, edge]
      exact Nat.le_min.mpr ⟨valid.arg right,IR.WordRelation.upper_sound (IR.WordRelation.flip_sound (cmp.edge_sound _ _)) y.toNat_lt⟩
    case reg.lit j k =>
      obtain ⟨rfl,rfl⟩ := chosen
      change Except.ok k = Except.ok y at right
      cases right
      rw [same, Range.seen left, edge]
      exact Nat.le_min.mpr ⟨valid.arg left,IR.WordRelation.upper_sound (cmp.edge_sound _ _) x.toNat_lt⟩
    case reg.reg i j =>
      split at chosen
      · rename_i h
        obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
        rw [same, Range.seen left]
        rw [edge] at h
        exact Nat.le_trans (IR.WordRelation.le_of_edge (cmp.edge_sound _ _) h.1) (valid.arg right)
      · split at chosen
        · rename_i h
          obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
          rw [same, Range.seen right]
          rw [edge] at h
          exact Nat.le_trans (IR.WordRelation.le_of_edge (IR.WordRelation.flip_sound (cmp.edge_sound _ _)) h.1) (valid.arg left)
        · contradiction
  case set d a =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,read,done⟩ := Result.bind_ok raw
    cases done
    exact Nat.le_trans (Range.set_word_le _ _) (valid.arg read)
  case countZeros side d a =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,_,done⟩ := Result.bind_ok raw
    cases done
    exact Nat.le_trans (Range.set_word_le _ _) (side.count_le x)
  case bin fn d a b =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    exact Nat.le_trans (Range.set_word_le _ _) (bin_bound valid left right)
  case divmod q r a b =>
    cases b <;> try contradiction
    rename_i k
    simp [learned] at chosen
    obtain ⟨⟨ok,ne⟩,rfl,rfl⟩ := chosen
    obtain ⟨x,read,next⟩ := Result.bind_ok raw
    obtain ⟨y,h,done⟩ := Result.bind_ok next
    change Except.ok k = Except.ok y at h
    cases h
    split at done <;> cases done
    · contradiction
    · rw [Range.word_eq (Range.set_other r _ q (by simpa using ne))]
      apply Nat.le_trans (Range.set_word_le _ _)
      rw [UInt64.toNat_div]
      exact WordProducts.div_mono (valid.arg read)
  case select fn d a b yes no =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,more⟩ := Result.bind_ok more
    obtain ⟨v,read,done⟩ := Result.bind_ok more
    cases done
    apply Nat.le_trans (Range.set_word_le _ _)
    by_cases h : selectsMin fn a b yes no = true
    · rw [if_pos h]
      obtain ⟨cmp,rfl,rfl⟩ : (fn = .lt ∨ fn = .le) ∧ yes = a ∧ no = b := by
        cases fn <;> simp [selectsMin] at h ⊢ <;> exact h
      have picked : v = if fn.eval x y then x else y := by
        cases test : fn.eval x y <;> simp [test,left,right] at read ⊢ <;> exact read.symm
      have smallest : (if fn.eval x y then x else y).toNat = min x.toNat y.toNat := by
        rcases cmp with rfl | rfl <;> simp only [IR.Cmp.eval, decide_eq_true_eq,
          UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> split <;> omega
      rw [picked,smallest]
      have leftBound := valid.arg left
      have rightBound := valid.arg right
      omega
    · rw [if_neg h]
      split at read
      · exact Nat.le_trans (valid.arg read) (Nat.le_max_left ..)
      · exact Nat.le_trans (valid.arg read) (Nat.le_max_right ..)
  case scalar d inst =>
    cases inst <;> try contradiction
    case boolSet v =>
      obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
      cases v <;> cases raw <;> exact Nat.le_trans (Range.set_word_le _ _) (by decide)
    case boolXor a b =>
      obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
      obtain ⟨_,result,done⟩ := Result.bind_ok raw
      obtain ⟨x,_,next⟩ := Result.bind_ok result
      obtain ⟨y,_,last⟩ := Result.bind_ok next
      cases last
      cases done
      apply Nat.le_trans (Range.set_word_le _ _)
      split <;> decide
    case bits prec i =>
      cases prec <;> try contradiction
      simp [learned] at chosen
      obtain ⟨_,rfl,rfl⟩ := chosen
      obtain ⟨_,result,ok⟩ := Result.bind_ok raw
      obtain ⟨bits,_,done⟩ := Result.bind_ok result
      cases done
      cases ok
      apply Nat.le_trans (Range.set_word_le _ _)
      have h : bits.toNat < 2^32 := bits.isLt
      simp
      omega
    case integer op a b =>
      by_cases take : op.transfersToWord out.ok
      · simp [learned,take] at chosen
        obtain ⟨rfl,rfl⟩ := chosen
        obtain ⟨_,effect,bound⟩ := transfer_word raw take
        rw [effect]
        exact Nat.le_trans (Range.set_word_le _ _) (Nat.le_trans (UInt64.le_iff_toNat_le.mp bound) (Nat.mod_le _ _))
      · simp [learned,take] at chosen
        obtain ⟨⟨cmp,word⟩,rfl,rfl⟩ := chosen
        exact compareSmall cmp word raw
  case byteLoad d src idx layout =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    obtain ⟨off,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · contradiction
    · obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
      exact Nat.le_trans (Range.set_word_le _ _)
        (UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits v m off.toNat layout))

/-- A bound learned without prior operand bounds holds on that edge. -/
theorem learned_initial (raw : runOp policy s m op = .ok out)
    (chosen : learned (.unknown 0) op out.ok = some (slot,w)) : Range.word out.slots slot ≤ w :=
  learned_sound (Valid.unknown s 0) raw chosen

theorem transfer_value (raw : runOp policy s m (.scalar d (.integer f a b)) = .ok out)
    (hit : readArg out.slots (.reg d) = .ok z) (converted : f.transfersToWord out.ok) :
    z ≤ f.src.upper.toNat.toUInt64 := by
  obtain ⟨_,effect,bound⟩ := transfer_word raw converted
  rw [effect] at hit
  rwa [readArg_written hit]

theorem get_forget (facts : Frame) (written : List Nat) (i : Nat) :
    (forget facts written).get? i = (facts.get? i).map (fun old => if i ∈ written then 0 else old) := by
  induction written generalizing facts with
  | nil => simp [forget]
  | cons dst rest ih =>
    simp only [forget, ih, Frame.get_put, Option.map_map, Function.comp_def]
    by_cases eq : dst = i
    · simp [eq]
    · simp [eq, Ne.symm eq]

/-- Replacing a learned bound has the same effect at every slot as first
    clearing all written slots, even if a write list repeats an index. -/
theorem get_replace (facts : Frame) (slots : List Nat) (dst code i : Nat) :
    ((forget facts (slots.erase dst)).put dst code).get? i = ((forget facts slots).put dst code).get? i := by
  simp only [Frame.get_put, get_forget, Option.map_map, Function.comp_def]
  by_cases same : i = dst
  · simp [same]
  · simp only [List.mem_erase_of_ne same]

/-- Forgetting the written slots is sound even if their replacements are arbitrary. -/
theorem Valid.kept (valid : Valid facts s) (same : ∀ i, i ∉ written → t[i]? = s[i]?) :
    Valid (forget facts written) t := by
  intro i code hit
  rw [get_forget] at hit
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some.mp hit
  by_cases cleared : i ∈ written
  · simp only [if_pos cleared,decode]
    exact word_le_max _
  · rw [if_neg cleared,Range.word_eq (same i cleared)]
    exact valid i old found

private theorem with_bound (valid : Valid facts s) (known : Range.word s slot ≤ cap) :
    Valid (facts.put slot (encode cap)) s := by
  intro i code hit
  rw [Frame.get_put] at hit
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some.mp hit
  by_cases same : slot = i
  · subst i
    simp only [↓reduceIte]
    exact encode_bound known (word_le_max _)
  · simpa [same] using valid i prior found

theorem Valid.step (valid : Valid facts s)
    (known : ∀ i w, learned facts op ok = some (i,w) → Range.word t i ≤ w)
    (keeps : ∀ {written}, Range.writtenSlots ok op = some written → ∀ i, i ∉ written → t[i]? = s[i]?) :
    Valid (transfer facts op ok) t := by
  let kept := match Range.writtenSlots ok op with
    | some slots => forget facts slots
    | none => Frame.unknown facts.size
  have retained : Valid kept t := by
    cases writes : Range.writtenSlots ok op with
    | none => simpa only [kept,writes] using Valid.unknown t facts.size
    | some slots => simpa only [kept,writes] using valid.kept (keeps writes)
  cases picked : learned facts op ok with
  | none => simpa [transfer,picked,kept] using retained
  | some pair =>
    obtain ⟨dst,cap⟩ := pair
    intro i code hit
    apply with_bound retained (known dst cap picked) i code
    cases writes : Range.writtenSlots ok op <;>
      simpa only [transfer,picked,writes,get_replace,kept] using hit

theorem Valid.primitive (valid : Valid facts s) (raw : runOp policy s m op = .ok out) :
    Valid (transfer facts op out.ok) out.slots :=
  valid.step (fun _ _ => learned_sound valid raw) (Range.reference_writes raw)

/-- The actual successful Reference operations of a straight-line worker. -/
inductive SuccessfulOps (policy : RunPolicy) : List Op → Slots → Slots → Prop where
  | done : SuccessfulOps policy [] s s
  | step (raw : runOp policy s m op = .ok out) (ok : out.ok = true)
      (rest : SuccessfulOps policy ops out.slots t) : SuccessfulOps policy (op :: ops) s t

private theorem fold_valid (run : SuccessfulOps policy ops s t) (valid : Valid facts s) :
    Valid (ops.foldl (fun bounds op => transfer bounds op true) facts) t := by
  induction run generalizing facts with
  | done => exact valid
  | step raw ok _ ih =>
    apply ih
    simpa only [ok] using valid.primitive raw

/-- Any bounds established by a caller also bound slot zero on a successful return. -/
theorem resultBound_sound (run : SuccessfulOps policy ops s t)
    (atEntry : Valid facts s) :
    Range.word t 0 ≤ resultBound facts ops := by
  let out := ops.foldl (fun bounds op => transfer bounds op true) facts
  have valid : Valid out t := fold_valid run atEntry
  change Range.word t 0 ≤ Frame.upper out (.reg 0)
  cases h : out.get? 0 with
  | none => simpa [Frame.upper,h,decode] using (word_le_max _ : Range.word t 0 ≤ wordMax)
  | some code => simpa [Frame.upper,h] using valid 0 code h

/-- The decoded sample and the one capture guard suffice for the store in the counted loop. -/
theorem guarded_result_fits (mapper : CheckedProc) (run : SuccessfulOps policy ops s t)
    (sample : Range.word s 0 ≤ inputMax) (capture : Range.word s 1 ≤ outputMax)
    (fits : resultBound (((entry mapper).put 0 (encode inputMax)).put 1
      (encode outputMax)) ops ≤ outputMax) : Range.word t 0 ≤ outputMax := by
  have initial : Valid (entry mapper) s := Valid.unknown s _
  exact Nat.le_trans (resultBound_sound run (with_bound (with_bound initial sample) capture)) fits

end Vive.Core.StoredWord
