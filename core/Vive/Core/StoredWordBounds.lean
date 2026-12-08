import Vive.Core.Optimize.Elision.Provider
import Vive.Core.Reference.ObjectCodec.Numbers
import Vive.Core.StoredWordPlan
import Vive.Core.SSA.WordFacts.Arithmetic
import Vive.Core.WordProductBounds
import Vive.Core.RangeHistory
import Vive.Core.CopyBytes.Writes
import Vive.Core.CopyBytes.Fields

namespace Vive.Core.IR
theorem Cmp.onIntervals_sound {cmp : Cmp} {alo ahi blo bhi a b : UInt64} {take : Bool}
    (al : alo ≤ a) (ah : a ≤ ahi) (bl : blo ≤ b) (bh : b ≤ bhi)
    (hit : cmp.onIntervals alo ahi blo bhi = some take) : cmp.eval a b = take := by
  cases cmp <;> simp only [Cmp.onIntervals, Cmp.eval] at *
  all_goals split at hit <;> (try split at hit) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] <;> try omega
  have ha : a = alo := UInt64.toNat_inj.mp (by omega)
  have hb : b = blo := UInt64.toNat_inj.mp (by omega)
  simpa [ha, hb] using hit
end Vive.Core.IR

namespace Vive.Core.StoredWord
open Reference

private def Valid (facts : Frame) (s : Slots) :=
  ∀ i code, facts.get? i = some code → Range.word s i ≤ decode code

private theorem full (x : UInt64) : x.toNat ≤ wordMax :=
  Nat.le_of_lt_succ x.toNat_lt

theorem encode_bound (h : n ≤ cap) (wide : n ≤ wordMax) : n ≤ decode (encode cap) := by
  unfold encode
  split <;> assumption

private theorem arg_bound (valid : Valid facts s) (read : readArg s a = .ok x) :
    x.toNat ≤ Frame.upper facts a := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok x at read
    cases read
    exact Nat.le_refl _
  | reg i =>
    cases found : facts.get? i with
    | none => simpa [Frame.upper,found,decode] using full x
    | some cap => simpa [Frame.upper,found,Range.seen read] using valid i cap found

private theorem width_fits (n : Nat) : n < 2^(width n) := by
  by_cases zero : n = 0
  · simp [width,zero]
  · simpa [width,zero] using (Nat.lt_log2_self (n := n))

/-- A transfer needs only bounds and the identity of literal operands. This
    applies equally to words read from a frame or from a checked expression. -/
theorem binaryUpper_sound {x y : UInt64} {fn : Bin} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (left : ∀ k, l = some k → k = x) (right : ∀ k, r = some k → k = y) :
    (fn.eval x y).toNat ≤ binaryUpper fn l r a b := by
  have wide := full (fn.eval x y)
  let bits := width (max a b)
  have xbits : x.toNat < 2^bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans hx (Nat.le_max_left ..)) (width_fits _)
  have ybits : y.toNat < 2^bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans hy (Nat.le_max_right ..)) (width_fits _)
  cases fn with
  | band =>
    change (x &&& y).toNat ≤ min _ _
    rw [UInt64.toNat_and]
    exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx,Nat.le_trans Nat.and_le_right hy⟩
  | bor =>
    change (x ||| y).toNat ≤ 2^bits - 1
    rw [UInt64.toNat_or]
    have h := Nat.or_lt_two_pow xbits ybits
    omega
  | xor =>
    change (x ^^^ y).toNat ≤ 2^bits - 1
    rw [UInt64.toNat_xor]
    have h := Nat.xor_lt_two_pow xbits ybits
    omega
  | add =>
    apply Nat.le_min.mpr ⟨wide,?_⟩
    change (x+y).toNat ≤ _
    rw [UInt64.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hx hy)
  | mul =>
    apply Nat.le_min.mpr ⟨wide,?_⟩
    change (x*y).toNat ≤ _
    rw [UInt64.toNat_mul]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)
  | shl =>
    cases r with
    | none => exact wide
    | some k =>
      cases right k rfl
      apply Nat.le_min.mpr ⟨wide,?_⟩
      simp only [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod,Nat.shiftLeft_eq]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ hx)
  | shr =>
    cases r with
    | none =>
      change (x >>> (y % 64)).toNat ≤ _
      rw [UInt64.toNat_shiftRight]
      exact Nat.le_trans (Nat.shiftRight_le ..) hx
    | some k =>
      cases right k rfl
      simp only [binaryUpper,IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,
        Nat.mod_mod,Nat.shiftRight_eq_div_pow]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) hx)
  | order => simp only [IR.Bin.eval,binaryUpper]; split <;> first | decide | (split <;> decide)
  | sub =>
    cases l with
    | none => exact wide
    | some k =>
      cases left k rfl
      simp only [binaryUpper]
      split
      · rename_i noWrap
        change (x-y).toNat ≤ _
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hy noWrap))]
        exact Nat.le_trans (Nat.sub_le ..) hx
      · exact wide
  | mulHi =>
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos 64)).mpr
    have product := WordProducts.reconstruct x y
    have cap := Nat.mul_le_mul hx hy
    omega
  | ashr | lanes => exact wide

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
  binBound_sound (arg_bound valid ra) (arg_bound valid rb)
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
      exact Nat.le_min.mpr ⟨arg_bound valid right,IR.WordRelation.upper_sound (IR.WordRelation.flip_sound (cmp.edge_sound _ _)) y.toNat_lt⟩
    case reg.lit j k =>
      obtain ⟨rfl,rfl⟩ := chosen
      change Except.ok k = Except.ok y at right
      cases right
      rw [same, Range.seen left, edge]
      exact Nat.le_min.mpr ⟨arg_bound valid left,IR.WordRelation.upper_sound (cmp.edge_sound _ _) x.toNat_lt⟩
    case reg.reg i j =>
      split at chosen
      · rename_i h
        obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
        rw [same, Range.seen left]
        rw [edge] at h
        exact Nat.le_trans (IR.WordRelation.le_of_edge (cmp.edge_sound _ _) h.1) (arg_bound valid right)
      · split at chosen
        · rename_i h
          obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
          rw [same, Range.seen right]
          rw [edge] at h
          exact Nat.le_trans (IR.WordRelation.le_of_edge (IR.WordRelation.flip_sound (cmp.edge_sound _ _)) h.1) (arg_bound valid left)
        · contradiction
  case set d a =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,read,done⟩ := Result.bind_ok raw
    cases done
    exact Nat.le_trans (Range.set_word_le _ _) (arg_bound valid read)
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
    · rename_i nonzero
      rw [Range.word_eq (Range.set_other r _ q (by simpa using ne))]
      apply Nat.le_trans (Range.set_word_le _ _)
      rw [UInt64.toNat_div]
      exact SSA.WordFacts.div_mono (arg_bound valid read) (UInt64.pos_iff_ne_zero.mpr (by simpa using nonzero))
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
      have leftBound := arg_bound valid left
      have rightBound := arg_bound valid right
      omega
    · rw [if_neg h]
      split at read
      · exact Nat.le_trans (arg_bound valid read) (Nat.le_max_left ..)
      · exact Nat.le_trans (arg_bound valid read) (Nat.le_max_right ..)
  case scalar d inst =>
    cases inst <;> try contradiction
    case integer op a b =>
      obtain ⟨fn,src,dst⟩ := op
      simp [learned,IntOp.transfersToWord] at chosen
      obtain ⟨⟨⟨hf,hs⟩,hd⟩,rfl,rfl⟩ := chosen
      subst dst
      obtain ⟨value,run,done⟩ := Result.bind_ok raw
      obtain ⟨x,_,run⟩ := Result.bind_ok run
      obtain ⟨y,_,run⟩ := Result.bind_ok run
      rcases hs with unsigned | ⟨ok,cast⟩
      · obtain ⟨result,bound⟩ := unsigned_transfer fn hf src unsigned x y
        simp [result, pure, Except.pure] at run
        subst value
        cases done
        exact Nat.le_trans (Range.set_word_le _ _) bound
      · have : fn = .cast := by cases fn <;> first | contradiction | rfl
        subst fn
        cases h : (IntOp.mk .cast src .word).eval x y <;> simp [h,pure,Except.pure] at run
        all_goals subst value; cases done
        · contradiction
        exact Nat.le_trans (Range.set_word_le _ _) (word_cast_bound src h).2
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
  learned_sound (by intro i code h; simp [Frame.get?] at h) raw chosen

theorem transfer_value (raw : runOp policy s m (.scalar d (.integer f a b)) = .ok out)
    (hit : readArg out.slots (.reg d) = .ok z) (converted : f.transfersToWord out.ok) :
    z ≤ f.src.upper.toNat.toUInt64 := by
  have bound := learned_initial raw (slot := d) (w := f.src.upper.toNat)
    (by simp [learned,converted])
  rw [Range.seen hit] at bound
  rw [UInt64.le_iff_toNat_le]
  have fits : f.src.upper.toNat < 2 ^ 64 := by
    obtain ⟨sg,w⟩ := f.src
    cases sg <;> cases w <;> decide
  change _ ≤ f.src.upper.toNat % 2^64
  rw [Nat.mod_eq_of_lt fits]
  exact bound

private theorem forget_valid (slots : List Nat) (outside : ∀ i code, facts.get? i = some code →
    i ∉ slots → Range.word t i ≤ decode code) : Valid (forget facts slots) t := by
  induction slots generalizing facts with
  | nil => intro i code hit; exact outside i code hit (by simp)
  | cons j rest ih =>
    apply ih
    intro i code hit notRest
    rw [Frame.get_put] at hit
    obtain ⟨prior,found,rfl⟩ := Option.map_eq_some.mp hit
    by_cases same : j = i
    · simp only [if_pos same,decode]
      exact full _
    · simpa [same] using outside i prior found (by simp [Ne.symm same,notRest])

private theorem with_bound (valid : Valid facts s) (known : Range.word s slot ≤ cap) :
    Valid (facts.put slot (encode cap)) s := by
  intro i code hit
  rw [Frame.get_put] at hit
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some.mp hit
  by_cases same : slot = i
  · subst i
    simp only [↓reduceIte]
    exact encode_bound known (full _)
  · simpa [same] using valid i prior found

private theorem transfer_sound (valid : Valid facts s)
    (known : ∀ i w, learned facts op ok = some (i,w) → Range.word t i ≤ w)
    (keeps : ∀ i, ((⟨i,i,i⟩ : Range.Rule).effect ok op).sameLimit → Range.word t i = Range.word s i) :
    Valid (transfer facts op ok) t := by
  let kept := match Range.writtenSlots ok op with
    | some slots => forget facts slots
    | none => Frame.unknown facts.size
  have retained : Valid kept t := by
    cases writes : Range.writtenSlots ok op with
    | none =>
      intro i code hit
      simp [kept,writes,Frame.get?] at hit
      rw [← hit.2]; exact full _
    | some slots =>
      simp only [kept,writes]
      apply forget_valid
      intro i code hit outside
      have frame : ((⟨i,i,i⟩ : Range.Rule).effect ok op).sameLimit := by
        unfold Range.Rule.effect
        rw [writes]
        split <;> simp [Range.Rule.writes,outside]
      rw [keeps i frame]
      exact valid i code hit
  cases picked : learned facts op ok with
  | none => simpa [transfer,picked,kept] using retained
  | some pair =>
    obtain ⟨dst,cap⟩ := pair
    simpa [transfer,picked,kept] using with_bound retained (known dst cap picked)

private theorem call_valid (valid : Valid facts s) (other : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid (transfer facts (.call name types args windows) ok) t :=
  transfer_sound valid (by intros; contradiction) (fun _ => (Range.writes other).2.2.1)

private theorem reaches {proc : CheckedProc}
    (fetch : proc.code[pc]? = some (.step op yes no)) (legal : ok = true ∨ CallFrame.canRefuse op) :
    (if ok then yes else no,transfer facts op ok) ∈ edges proc pc facts := by
  cases ok <;> simp_all [edges,outcomes]

private theorem edge_sound (valid : Valid facts s) (step : Reference.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc pc facts ∧ Valid out t := by
  cases step with
  | jump atPC => exact ⟨facts,by simp [edges,outcomes,atPC],valid⟩
  | @op m instr out yes no atPC raw =>
    exact ⟨_,reaches atPC (CallFrame.ordinary raw),transfer_sound valid
      (fun _ _ => learned_sound valid raw) (fun i => (Range.run_permits ⟨i,i,i⟩ raw).2.2.1)⟩
  | @scheduled instr yes no ok _ atPC event =>
    refine ⟨_,reaches atPC (CallFrame.scheduled event),
      transfer_sound valid ?_ ?_⟩
    · cases event <;> intro _ _ hit <;> contradiction
    · cases event <;> intro _ hit <;> contradiction
  | @denied instr yes _ atPC why =>
    refine ⟨_,reaches (ok := false) atPC (.inr (CallFrame.denied why)),
      transfer_sound valid ?_ (fun _ _ => rfl)⟩
    cases why <;> intro _ _ hit <;> contradiction
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨_,reaches (ok := false) atPC (.inr rfl),
      call_valid valid (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    exact ⟨_,reaches (ok := ok) atPC (.inr rfl),
      call_valid valid (Range.call_other _ returned _)⟩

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
    simpa only [ok] using transfer_sound valid
      (fun _ _ => learned_sound valid raw) (fun i => (Range.run_permits ⟨i,i,i⟩ raw).2.2.1)

/-- Any bounds established by a caller also bound slot zero on a successful return. -/
theorem resultBound_sound (run : SuccessfulOps policy ops s t)
    (atEntry : ∀ i code, facts.get? i = some code → Range.word s i ≤ decode code) :
    Range.word t 0 ≤ resultBound facts ops := by
  let out := ops.foldl (fun bounds op => transfer bounds op true) facts
  have valid : Valid out t := fold_valid run atEntry
  change Range.word t 0 ≤ Frame.upper out (.reg 0)
  cases h : out.get? 0 with
  | none => simpa [Frame.upper,h,decode] using (full _ : Range.word t 0 ≤ wordMax)
  | some code => simpa [Frame.upper,h] using valid 0 code h

/-- The decoded sample and the one capture guard suffice for the store in the counted loop. -/
theorem guarded_result_fits (mapper : CheckedProc) (run : SuccessfulOps policy ops s t)
    (sample : Range.word s 0 ≤ inputMax) (capture : Range.word s 1 ≤ outputMax)
    (fits : resultBound (((entry mapper).put 0 (encode inputMax)).put 1
      (encode outputMax)) ops ≤ outputMax) : Range.word t 0 ≤ outputMax := by
  have initial : Valid (entry mapper) s := by
    intro i code hit
    simp [entry,Frame.get?] at hit
    rw [← hit.2]; exact full _
  exact Nat.le_trans (resultBound_sound run (with_bound (with_bound initial sample) capture)) fits

private theorem join_valid (right : Valid r s) : Valid (Frame.join l r) s := by
  intro i w found
  by_cases all : w = 0
  · subst w; exact full _
  obtain ⟨a,b,_,hr,rfl⟩ := Frame.get_join l r i w found all
  cases a <;> cases b <;> simp [Frame.joinValue,decode] at *
  all_goals first | exact full _ | exact Nat.le_trans (right _ _ hr) (Nat.le_max_right ..)

private theorem register_bound (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.bound? pc j = some cap) (value : readArg s (.reg j) = .ok w) : w.toNat ≤ cap := by
  cases plan with
  | none => contradiction
  | some c =>
    have initialOK : Valid (entry proc) start := by
      intro i code found
      simp [entry,Frame.get?] at found
      rw [← found.2]
      exact full _
    obtain ⟨facts,found,correct⟩ := Analysis.closed_facts_on_visit c.closed initialOK
      (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) edge_sound trace
    change (c.table[pc]?).join = some facts at found
    change ((c.table[pc]?).join.bind fun fs => (fs.get? j).map decode) = some cap at hit
    rw [found] at hit
    cases atSlot : facts.get? j with
    | none => simp [atSlot] at hit
    | some code =>
      simp [atSlot] at hit
      simpa [← hit,Range.seen value] using correct j code atSlot

/-- A reachable word has the compiler's upper bound after any loop backedge,
    refused window or ordinary call return. -/
theorem Plan.upper_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok w at value
    cases value
    exact Nat.le_of_eq (Option.some.inj hit)
  | reg j => exact register_bound plan trace hit value

theorem Plan.upper_bound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.upper_on_visit trace.toRaw hit value

private theorem minimum_le {s : Slots} (read : readArg s a = .ok w) : minimum a ≤ w := by
  cases a with
  | reg => exact UInt64.zero_le
  | lit n =>
    change Except.ok n = Except.ok w at read
    cases read
    exact UInt64.le_refl _

theorem le_ceiling (h : w.toNat ≤ n) : w ≤ ceiling n := by
  apply UInt64.le_iff_toNat_le.mpr
  have fits : min n wordMax < 2^64 := Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide)
  simpa [ceiling, Nat.mod_eq_of_lt fits] using
    (Nat.le_min.mpr ⟨h,full w⟩ : w.toNat ≤ min n wordMax)

theorem Plan.comparison_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  cases hx : plan.upper? pc x with
  | none => simp [Plan.comparison?,hx] at decided
  | some m =>
    cases hy : plan.upper? pc y with
    | none => simp [Plan.comparison?,hx,hy] at decided
    | some n =>
      apply cmp.onIntervals_sound (minimum_le left) (le_ceiling (plan.upper_on_visit trace hx left))
        (minimum_le right) (le_ceiling (plan.upper_on_visit trace hy right))
      simpa [Plan.comparison?,hx,hy] using decided

theorem Plan.comparison_sound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.comparison_on_visit trace.toRaw decided left right

theorem Plan.value_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (value : readArg s arg = .ok w) : w ≤ layout.maxValue := by
  cases arg with
  | lit => contradiction
  | reg j =>
    cases found : plan.bound? pc j with
    | none => simp [Plan.admits,found] at hit
    | some cap =>
      simp [Plan.admits,found] at hit
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (plan.upper_bound (a := .reg j) reach found value) hit)

private def Advanced (inputs : InputPlan) (proc : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ facts, Valid facts s → ∃ out, (dst,out) ∈ heldEdges inputs.writes proc pc facts ∧ Valid out t

private theorem advanced_call (site : proc.code[pc]? = some (.step (.call name types args ws) yes no))
    (ok : Bool) (same : ∀ i, i ∉ inputs.writes name args → t[i]? = s[i]?) :
    Advanced inputs proc pc s (if ok then yes else no) t := by
  intro facts valid
  refine ⟨forget facts (inputs.writes name args),?_,?_⟩
  · cases ok <;> simp [heldEdges,site]
  · exact call_valid (name := name) (types := types) (windows := ws) (ok := ok) valid same

private theorem heldVisit (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots) :
    Analysis.Visit (Advanced inputs proc) start pc slots := by
  induction trace with
  | entry => exact .entry
  | jump _ site ih =>
    refine .next ih fun facts ok => ?_
    simpa [heldEdges,site] using edge_sound ok (.jump (policy := policy) site)
  | op _ site ran ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      contradiction
    · exact edge_sound ok (.op site ran)
  | denied _ site why ih =>
    refine .next ih fun facts ok => ?_
    have eligible := Provider.mayDeny why
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases eligible
    · exact edge_sound ok (.denied (policy := policy) site eligible)
  | scheduled _ site obs ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases obs
    · exact edge_sound ok (.scheduled (policy := policy) site obs)
  | windowRefused _ site _ ih => exact .next ih (advanced_call site false fun _ _ => rfl)
  | call _ site prep found child _ ih _ =>
    exact .next ih (advanced_call site _ fun _ kept => held.call prep found child kept)
  | native _ site prep found _ reply ih =>
    exact .next ih (advanced_call site _ fun _ kept => held.native prep found reply kept)

theorem retained_bound (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots)
    (row : (retainedBounds inputs.writes proc).bind (fun table => table[pc]?.join) = some facts)
    (read : readArg slots arg = .ok w) : w.toNat ≤ Frame.upper facts arg := by
  obtain ⟨table,solved,atPC⟩ := Option.bind_eq_some.mp row
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some.mp solved
  have initialOK : Valid (entry proc) start := by
    intro i code found
    simp [entry,Frame.get?] at found
    rw [← found.2]
    exact full _
  obtain ⟨_,eq,valid⟩ := Analysis.closed_facts_on_visit c.closed initialOK
    (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) (fun ok next => next _ ok) (heldVisit held trace)
  have := Option.some.inj (eq.symm.trans atPC)
  subst facts
  exact arg_bound valid read

end Vive.Core.StoredWord
