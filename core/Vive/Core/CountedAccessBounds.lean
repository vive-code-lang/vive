import Vive.Core.LowWordBounds
import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.Loops.LapProof
import Vive.Core.StoredWordBounds

namespace Vive.Core.CountedAccess
open Reference

/-- Room for the final cell allows an incomplete trailing record.
    Wrapping the capacity addition can only reduce the admitted count. -/
theorem Need.strided_capacity_fit {len width stride lim : Nat} (positive : 0 < width)
    (sized : width ≤ stride) (active : 0 < lim)
    (fit : lim ≤ ((len + (stride-width)) % UInt64.size) / stride) :
    (lim - 1) * stride + width ≤ len := by
  have whole := (Nat.le_div_iff_mul_le (by omega : 0 < stride)).mp fit
  have cap := Nat.mod_le (len + (stride-width)) UInt64.size
  have step : (lim - 1) * stride + stride = lim * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ lim)]
  omega

def Loop.active (loop : Loop proc ranges) (s : Slots) := ∃ i n,
  readArg s (.reg loop.index) = .ok i ∧ readArg s loop.limit = .ok n ∧ i < n

/-- Completed original laps on the successful spine. Other outcomes transfer
    to their original checked continuations, outside this version. -/
inductive Laps (loop : Loop proc ranges) (policy : RunPolicy) (entry : Slots) :
    Nat → Slots → Prop where
  | start : Laps loop policy entry 0 entry
  | next : Laps loop policy entry j s → loop.active s →
      Loops.Runs proc policy loop.head loop.body s t → Laps loop policy entry (j+1) t

private theorem Laps.word {loop : Loop proc ranges} (laps : Laps loop policy entry j s)
    (advance : Loops.Advances proc slot loop.head loop.body stride)
    (start : readArg entry (.reg slot) = .ok base) :
    readArg s (.reg slot) = .ok (UInt64.ofNat (base.toNat + j * stride.toNat)) := by
  induction laps with
  | start => simpa using start
  | next _ _ ran ih =>
    have h := advance.follow ran ih
    simpa [Nat.succ_mul,← Nat.add_assoc,UInt64.ofNat_add] using h

private theorem Laps.kept {loop : Loop proc ranges} (laps : Laps loop policy entry j s)
    (stable : Loops.keeps proc slot loop.head loop.body = true) : s[slot]? = entry[slot]? := by
  induction laps with
  | start => rfl
  | next _ _ ran ih => exact (ran.kept stable).trans ih

private theorem Laps.limit (laps : Laps loop policy entry j s) : readArg s loop.limit = readArg entry loop.limit := by
  induction laps with
  | start => rfl
  | next _ _ ran ih => exact (ran.keptArg loop.trip.stable).trans ih

private theorem Laps.active_count {start stop : UInt64} (laps : Laps loop policy entry j s) (test : loop.active s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (begins : start.toNat ≤ stop.toNat) (within : j ≤ stop.toNat - start.toNat) :
    j < stop.toNat - start.toNat := by
  obtain ⟨i,n,atIndex,atLimit,less⟩ := test
  rw [laps.word loop.trip.advances control] at atIndex
  rw [laps.limit,limit] at atLimit
  cases atIndex
  cases atLimit
  have fits : start.toNat + j < UInt64.size := Nat.lt_of_le_of_lt (by omega) stop.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at less
  rw [show (1 : UInt64).toNat = 1 from rfl,Nat.mul_one,UInt64.toNat_ofNat_of_lt' fits] at less
  omega

private theorem Laps.count {start stop : UInt64} (laps : Laps loop policy entry j s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (begins : start.toNat ≤ stop.toNat) : j ≤ stop.toNat - start.toNat := by
  induction laps with
  | start => exact Nat.zero_le _
  | next prev active _ ih => exact prev.active_count active control limit begins ih

private theorem bin_result (atPC : p.code[pc]? = some (.step (.bin fn dst a b) yes no))
    (raw : RawStep p policy pc s next t)
    (read : readArg t (.reg dst) = .ok n) : ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ n = fn.eval x y := by
  cases raw with
  | op hit executed =>
    rw [atPC] at hit
    cases hit
    obtain ⟨x,left,more⟩ := Result.bind_ok executed
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    refine ⟨x,y,left,right,?_⟩
    by_cases bound : dst < s.size
    · simpa [readArg,liveAt,Array.getElem?_setIfInBounds_self_of_lt bound,bind,Except.bind,pure,Except.pure] using read.symm
    · have absent : (s.setIfInBounds dst (some (.word (fn.eval x y))))[dst]? = none :=
        by simp [getElem?_eq_none_iff, Nat.le_of_not_gt bound]
      simp [readArg,liveAt,absent,bind,Except.bind] at read
  | scheduled hit observed => rw [atPC] at hit; cases hit; cases observed
  | denied hit why => rw [atPC] at hit; cases hit; cases why
  | jump hit | windowRefused hit | call hit => rw [atPC] at hit; cases hit

private theorem singleton (raw : RawStep p policy pc s next t) : Loops.Runs p policy next [pc] s t :=
  .step raw .done

private abbrev Inputs := Arg → UInt64 → Prop
private def Inputs.available (given : Inputs) (s : Slots) :=
  ∀ arg value, given arg value → readArg s arg = .ok value

private def Address.value (addr : Address) (narrow : Bool) (given : Inputs) (i n : UInt64) : Prop :=
  match addr with
  | .counter => LowWord.agrees narrow n i
  | .source a => ∀ y, given a y → LowWord.agrees narrow n y
  | .product pitch => ∀ step, given pitch step → LowWord.agrees narrow n (i * step)
  | .shifted origin pitch => ∀ first step, given origin first → given pitch step →
    LowWord.agrees narrow n (first + i * step)

private def Products.holds (state : Products narrow) (i : Nat) (x : UInt64) (given : Inputs) (s : Slots) :=
  (state.counter → readArg s (.reg i) = .ok x) ∧
    ∀ d addr n, state.scales[d]? = some addr → readArg s (.reg d) = .ok n → addr.value narrow given x n

private theorem Products.order (hit : factor i a b = some k) :
    (a = .reg i ∧ b = k) ∨ (b = .reg i ∧ a = k) := by
  unfold factor at hit
  split at hit <;> simp_all

private theorem Products.part_value (state : Products narrow) (ok : state.holds index i given s)
    (live : state.counter) (seen : given.available s) (read : readArg s a = .ok x) :
    (state.part index a).value narrow given i x := by
  have src : (Address.source a).value narrow given i x := by
    intro v hit
    rw [Except.ok.inj (read.symm.trans (seen _ _ hit))]
    simp [LowWord.agrees]
  cases a with
  | lit => exact src
  | reg n =>
    by_cases same : n = index
    · subst n
      rw [Except.ok.inj (read.symm.trans (ok.1 live))]
      simp [part,Address.value,LowWord.agrees]
    · simp only [part,same,↓reduceIte]
      split
      · rename_i term found
        exact ok.2 _ _ _ found read
      · exact src

private theorem congr_word (f : Bin) (modular : LowWord.modular f) (a : LowWord.agrees narrow x u)
    (b : LowWord.agrees narrow y v) : LowWord.agrees narrow (f.eval x y) (f.eval u v) := by
  cases narrow
  · change x = u at a
    change y = v at b
    rw [a,b]
    rfl
  · exact LowWord.modular_congr modular a b

private theorem Address.times_value (a b : Address) (hit : a.times b = some term)
    (left : a.value narrow given i x) (right : b.value narrow given i y) :
    term.value narrow given i (x*y) := by
  unfold times at hit
  split at hit <;> try contradiction
  all_goals cases Option.some.inj hit
  · intro step pitch
    exact congr_word .mul rfl left (right step pitch)
  · intro step pitch
    rw [UInt64.mul_comm x y]
    exact congr_word .mul rfl right (left step pitch)

private theorem Address.plus_value (a b : Address) (hit : a.plus b = some term)
    (left : a.value narrow given i x) (right : b.value narrow given i y) :
    term.value narrow given i (x+y) := by
  unfold plus at hit
  split at hit <;> try contradiction
  all_goals cases Option.some.inj hit
  · intro first step origin pitch
    rw [UInt64.add_comm x y]
    exact congr_word .add rfl (right first origin) (left step pitch)
  · intro first step origin pitch
    exact congr_word .add rfl (left first origin) (right step pitch)

private theorem Address.low (addr : Address) (h : addr.value true given i x) :
    addr.value true given i (x &&& 0xffffffff) := by
  have mask : (x &&& 0xffffffff).toUInt32 = x.toUInt32 := by
    rw [UInt64.toUInt32_and]
    change x.toUInt32 &&& (4294967295 : UInt32) = x.toUInt32
    bv_decide
  cases addr <;> simpa only [value, LowWord.agrees, ↓reduceIte, mask] using h

private theorem Products.assigned (state : Products narrow) (given : Inputs)
    (hit : state.assignment i op = some addr) (writes : Range.writtenSlots true op = some [d])
    (atPC : p.code[pc]? = some (.step op yes no)) (raw : RawStep p policy pc s target t)
    (ok : state.holds i x given s) (seen : given.available s) (live : state.counter)
    (read : readArg t (.reg d) = .ok n) : addr.value narrow given x n := by
  unfold assignment at hit
  split at hit <;> try contradiction
  · simp [Range.writtenSlots] at writes
    subst d
    obtain ⟨l,r,left,right,eq⟩ := bin_result atPC raw read
    change n = l * r at eq
    rw [eq]
    exact Address.times_value _ _ hit (state.part_value ok live seen left) (state.part_value ok live seen right)
  · simp [Range.writtenSlots] at writes
    subst d
    obtain ⟨l,r,left,right,eq⟩ := bin_result atPC raw read
    change n = l + r at eq
    rw [eq]
    exact Address.plus_value _ _ hit (state.part_value ok live seen left) (state.part_value ok live seen right)
  · simp [Range.writtenSlots] at writes
    subst d
    split at hit <;> try contradiction
    rename_i guard
    obtain ⟨rfl,rfl⟩ := guard
    cases hit
    obtain ⟨l,r,left,right,eq⟩ := bin_result atPC raw read
    cases right
    change n = l &&& 0xffffffff at eq
    rw [eq]
    exact Address.low _ (state.part_value ok live seen left)

private theorem Products.advance {state : Products narrow} {given : Inputs} (raw : RawStep p policy pc s target t)
    (h : Products.holds state i x given s) (seen : given.available s) :
    (state.next i p.code[pc]?).holds i x given t := by
  obtain ⟨ok,_,unchanged,_⟩ := FixedGroups.raw_edge raw
  unfold next
  split
  · rename_i _ jump
    have kept : ∀ j, t[j]? = s[j]? := fun j => unchanged j (by simp [FixedGroups.untouched,jump])
    exact ⟨fun live => (readArg_reg_congr (kept i)).trans (h.1 live),
      fun j addr n found read => h.2 j addr n found ((readArg_reg_congr (kept j)).symm.trans read)⟩
  · rename_i op yes no atPC
    have kept : ∀ j, Range.preservesSlot j op → t[j]? = s[j]? := by
      intro j keep
      obtain ⟨changed,known,apart⟩ := Range.preservesSlot_on_edge keep ok
      exact unchanged j (by simp [FixedGroups.untouched,atPC,known,apart])
    split
    · rename_i writes
      have all : ∀ j, t[j]? = s[j]? := fun j => kept j (by simp [Range.preservesSlot,writes])
      exact ⟨fun live => (readArg_reg_congr (all i)).trans (h.1 live),
        fun j addr n found read => h.2 j addr n found ((readArg_reg_congr (all j)).symm.trans read)⟩
    · rename_i d writes
      have away : ∀ j, j ≠ d → t[j]? = s[j]? := fun j different =>
        kept j (by simp [Range.preservesSlot,writes,different])
      constructor
      · intro live
        simp only [Bool.and_eq_true,bne_iff_ne] at live
        exact (readArg_reg_congr (away i live.2)).trans (h.1 live.1)
      · intro j addr n found read
        dsimp only at found
        by_cases same : d = j
        · subst j
          split at found
          · rename_i f equation
            split at found
            · rename_i live
              simp at found
              subst f
              exact assigned state given equation writes atPC raw h seen live read
            · simp at found
          · simp at found
        · apply h.2 j addr n _ ((readArg_reg_congr (away j (Ne.symm same))).symm.trans read)
          split at found <;> (try split at found) <;>
            simpa [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,same] using found
    · simp [holds]
  · simp [holds]

private theorem Products.prefix {state : Products narrow} {pcs : List Nat} {j : Nat} {given : Inputs} (atPC : pcs[j]? = some pc)
    (ran : Loops.Runs p policy pc (pcs.take j) s t)
    (stable : ∀ a n, given a n → Loops.keepsArg p pc (pcs.take j) a)
    (h : Products.holds state i x given s) (seen : given.available s) :
    ∃ last : Products narrow, last.holds i x given t ∧
      last.observe i p.code[pc]? = ((scan p i state pcs)[j]?).join := by
  induction pcs generalizing j s state with
  | nil => simp at atPC
  | cons here rest ih =>
    cases j with
    | zero => cases ran; cases atPC; exact ⟨state,h,rfl⟩
    | succ j =>
      simp only [scan,List.getElem?_cons_succ]
      cases ran with
      | step raw tail =>
        refine ih atPC tail ?_ (advance raw h seen) ?_
        · intro a n input
          have whole := stable a n input
          cases a with
          | lit => rfl
          | reg slot => exact (Bool.and_eq_true_iff.mp whole).2
        · intro a n input
          have value := seen a n input
          have whole := stable a n input
          cases a with
          | lit => exact value
          | reg slot =>
            obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp whole
            exact (readArg_reg_congr ((singleton raw).kept (by simpa [Loops.keeps] using first))).trans value

private def supplied (loop : Loop p ranges) (entry : Slots) : Inputs :=
  fun a n => Loops.keepsArg p loop.head loop.body a ∧ readArg entry a = .ok n

private theorem Laps.products {loop : Loop p ranges} (laps : Laps loop policy entry j current) (atPC : loop.body[o]? = some pc)
    (ran : Loops.Runs p policy pc (loop.body.take o) current s)
    (counter : readArg current (.reg loop.index) = .ok x) (narrow := false) :
    (∃ state : Products narrow, state.holds loop.index x (supplied loop entry) s ∧
      state.observe loop.index p.code[pc]? = ((CountedAccess.products loop.toSpine narrow)[o]?).join) ∧
    (supplied loop entry).available s := by
  have seen : (supplied loop entry).available current := by
    rintro k y ⟨kept,factor⟩
    cases k with
    | lit => exact factor
    | reg => exact (readArg_reg_congr (laps.kept kept)).trans factor
  have stable : ∀ a n, supplied loop entry a n → Loops.keepsArg p pc (loop.body.take o) a := by
    rintro k y ⟨kept,_⟩
    cases k with
    | lit => rfl
    | reg => exact Loops.keeps_take atPC kept
  have initial : Products.holds ({} : Products narrow) loop.index x (supplied loop entry) current := by simp [Products.holds,counter]
  exact ⟨by simpa [CountedAccess.products] using Products.prefix atPC ran stable initial seen,
    fun k y h => (ran.keptArg (stable k y h)).trans (seen k y h)⟩

/-- The 32-bit scratch word is initialized from the entry state and
    advanced by the original pitch after each completed lap. -/
def Progression.term (origin start pitch : UInt64) : Nat → UInt32
  | 0 => (origin + start * pitch).toUInt32
  | j+1 => term origin start pitch j + pitch.toUInt32

private theorem Progression.term_eq (origin start pitch : UInt64) (j : Nat) :
    term origin start pitch j = (origin + UInt64.ofNat (start.toNat + j) * pitch).toUInt32 := by
  induction j with
  | zero => simp [term]
  | succ j ih =>
    rw [term,ih,← Nat.add_assoc,UInt64.ofNat_add (start.toNat+j) 1,UInt64.add_mul]
    simp [UInt64.add_assoc,← UInt64.toUInt32_add]

/-- Replacing the source of the bitwise AND preserves its result, even
    when the index and coefficients have been narrowed separately. -/
theorem Progression.on_visit {loop : Loop p ranges} (series : Progression p loop.toSpine)
    {origin pitch : UInt64} (laps : Laps loop policy entry j current)
    (before : Loops.Runs p policy series.pc (loop.body.take series.ordinal) current s)
    (start : readArg entry (.reg loop.index) = .ok i)
    (initial : readArg entry series.origin = .ok origin)
    (stride : readArg entry series.pitch = .ok pitch)
    (raw : RawStep p policy series.pc s target t) (read : readArg t (.reg series.dst) = .ok n) :
    n = (term origin i pitch j).toUInt64 &&& series.mask := by
  have progress := laps.word loop.trip.advances start
  obtain ⟨⟨state,h,found⟩,seen⟩ := laps.products series.atPC before progress true
  obtain ⟨a,no,edge⟩ := series.observed
  rw [series.result,edge] at found
  change (if state.counter then some (state.part loop.index a) else none) =
    some (Address.shifted series.origin series.pitch) at found
  split at found <;> try contradiction
  rename_i live
  have shape := Option.some.inj found
  obtain ⟨l,r,left,right,value⟩ := bin_result edge raw read
  have held := state.part_value h live seen left
  rw [shape] at held
  have same : l.toUInt32 = term origin i pitch j := by
    rw [term_eq]
    simpa [LowWord.agrees,UInt64.toUInt32_add,UInt64.toUInt32_mul] using
      held origin pitch ⟨series.stableOrigin,initial⟩ ⟨series.stablePitch,stride⟩
  cases right
  change n = l &&& series.mask at value
  have small := series.small
  change series.mask.toNat ≤ 4294967295 at small
  rw [value]
  exact LowWord.mask_congr (by simp [same]) (by omega)

def Need.Satisfied (entry : Slots) (count : Nat) : Need → Prop
  | .series view start width pitch rows => ∃ parent first bytes stride limit,
      readByteView entry view = .ok parent ∧ readArg entry start = .ok first ∧
      readArg entry width = .ok bytes ∧ readArg entry pitch = .ok stride ∧ readArg entry rows = .ok limit ∧
      bytes ≠ 0 ∧ ByteRanges.RowWindows.Fits parent.length.toUInt64 first bytes stride limit
  -- A covered endpoint fits in a word because native view lengths are words.
  | .product view width limit stride => ∃ stop step, readArg entry limit = .ok stop ∧
      readArg entry stride = .ok step ∧ (stop.toNat-1)*step.toNat + width ≤ Range.extent entry view ∧
      (stop.toNat-1)*step.toNat < 2^64
  | .extent view bytes => bytes ≤ Range.extent entry view
  | .cursor view slot stride => ∃ base, readArg entry (.reg slot) = .ok base ∧
      base.toNat ≤ Range.extent entry view ∧ count ≤ (Range.extent entry view - base.toNat) / stride

/-- The series guard at entry and the current header test suffice at the
    certified site. The borrowed descriptor is stable even across byte writes. -/
theorem Window.on_visit (loop : Loop proc ranges) (w : Window proc loop.toSpine) {width pitch : UInt64}
    (laps : Laps loop policy entry j current) (test : loop.active current)
    (before : Loops.Runs proc policy w.pc (loop.body.take w.ordinal) current s)
    (backing : readByteView entry w.view = .ok parent)
    (first : readArg entry w.start = .ok origin) (count : readArg entry w.width = .ok width)
    (step : readArg entry w.pitch = .ok pitch) (limit : readArg entry loop.limit = .ok rows)
    (fit : w.need.Satisfied entry remaining) :
    ∃ i, readArg s (.reg loop.index) = .ok i ∧ readByteView s w.view = .ok parent ∧
      readArg s w.width = .ok width ∧
      readWindowStart s w.start parent.length.toUInt64 width (some ⟨w.pitch,loop.limit,.reg loop.index⟩) =
        .ok (some (origin + i*pitch)) ∧
      (origin + i*pitch).toNat + width.toNat ≤ parent.length := by
  simp [Window.need, Need.Satisfied, backing, first, count, step, limit] at fit
  obtain ⟨nonempty, fits⟩ := fit
  have kept (k : Arg) (stable : Loops.keepsArg proc loop.head loop.body k) :
      readArg s k = readArg entry k := by
    cases k with
    | lit => rfl
    | reg =>
      exact readArg_reg_congr ((before.kept (Loops.keeps_take w.atPC stable)).trans (laps.kept stable))
  obtain ⟨i,n,index,stop,lt⟩ := test
  have same : readArg s (.reg loop.index) = .ok i := by simpa using w.sameIndex.follow before index
  rw [laps.limit,limit] at stop
  cases stop
  refine ⟨i,same,?_,(kept _ w.stableWidth).trans count,?_,?_⟩
  · have unchanged := (before.kept (Loops.keeps_take w.atPC w.stableView)).trans (laps.kept w.stableView)
    simpa only [readByteView,liveAt,unchanged] using backing
  · simp only [readWindowStart,kept _ w.stableStart,kept _ w.stablePitch,kept _ loop.trip.stable,
      first,step,limit,same]
    change Except.ok (ByteRanges.RowWindows.offset? parent.length.toUInt64 origin width pitch rows i) = _
    simp only [ByteRanges.RowWindows.offset?,lt,fits,and_self,if_true,if_neg nonempty]
  · exact Nat.le_trans (ByteRanges.RowWindows.member_exact nonempty fits lt).1 (Nat.mod_le _ _)

/-- On the fitted copy, both orders of the same product have zero high word.
    The active header and unchanged operands identify the exact current lap. -/
theorem Loop.high_zero (loop : Loop proc ranges) (hit : (loop.fittedProducts[o]?).getD false = true)
    (code : proc.code[pc]? = some (.step (.bin .mulHi d a b) yes no))
    (atPC : loop.body[o]? = some pc) (laps : Laps loop policy entry j current) (active : loop.active current)
    (ran : Loops.Runs proc policy pc (loop.body.take o) current s)
    (fits : ∀ f ∈ loop.fields, f.need.Satisfied entry count)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : IR.Bin.mulHi.eval x y = 0 := by
  let scales := Std.HashSet.ofList (loop.fields.filterMap Field.scale?)
  have found : ∃ k, ((products loop.toSpine)[o]?).join = some (.product k) ∧ scales.contains k := by
    unfold fittedProducts at hit
    dsimp only at hit
    split at hit
    · simp at hit
    · rw [Array.getElem?_map] at hit
      cases h : (products loop.toSpine)[o]? with
      | none => simp [h] at hit
      | some k =>
        cases k with
        | none => simp [h] at hit
        | some addr =>
          cases addr with
          | product k => exact ⟨k,rfl,by simpa [h,scales] using hit⟩
          | shifted | source | counter => simp [h] at hit
  obtain ⟨k,observed,known⟩ := found
  unfold scales at known
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap] at known
  obtain ⟨field,member,scale⟩ := known
  have fitted := fits field member
  cases cover : field.coverage with
  | fixed | strided | shifted => simp [Field.scale?,cover] at scale
  | scaled slot atSlot stride product kept =>
    simp only [Field.scale?,cover,Option.some.injEq] at scale
    subst k
    simp only [Field.need,cover,Need.Satisfied] at fitted
    obtain ⟨last,step,limit,factor,_,bound⟩ := fitted
    obtain ⟨i,n,counter,stop,lt⟩ := active
    rw [laps.limit,limit] at stop
    cases stop
    rw [UInt64.lt_iff_toNat_lt] at lt
    have upper := Nat.mul_le_mul_right step.toNat (show i.toNat ≤ last.toNat-1 by omega)
    have high := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt upper bound)
    obtain ⟨⟨state,facts,seen⟩,available⟩ := laps.products atPC ran counter
    have value := available _ _ ⟨kept,factor⟩
    rw [code,observed] at seen
    simp only [Products.observe] at seen
    split at seen <;> try contradiction
    rename_i unchanged
    have current := facts.1 unchanged
    obtain ⟨v,seen,eq⟩ := Option.map_eq_some'.mp seen
    cases eq
    rcases Products.order seen with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [current] at left
      rw [value] at right
      cases left; cases right
      simp [IR.Bin.eval,high]
    · rw [current] at right
      rw [value] at left
      cases left; cases right
      simp [IR.Bin.eval,Nat.mul_comm x.toNat,high]

/-- The entire checked field fits after any completed laps and the actual
    prefix reaching this field. The proof uses instruction order from the CFG,
    including multi-byte fields, nonzero base offsets and coalesced exits. -/
theorem Field.on_visit (loop : Loop proc ranges) (field : Field proc ranges loop.toSpine)
    (visited : Analysis.Visit (RawStep proc policy) init field.pc s)
    (laps : Laps loop policy entry j current) (test : loop.active current)
    (before : Loops.Runs proc policy field.pc (loop.body.take field.ordinal) current s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (active : start.toNat < stop.toNat) (guard : field.need.Satisfied entry (stop.toNat-start.toNat))
    (address : readArg s field.index = .ok offset) : offset.toNat + field.layout.bytes ≤ Range.extent s field.view := by
  have stable := before.kept (Loops.keeps_take field.atPC field.stable)
  rw [Range.extent_eq (stable.trans (laps.kept field.stable))]
  cases cover : field.coverage with
  | fixed cap known =>
    have bound := ranges.upper_on_visit visited known address
    simp [Field.need,cover,Need.Satisfied] at guard
    omega
  | scaled slot atSlot scale product kept =>
    simp only [Field.need,cover,Need.Satisfied] at guard
    obtain ⟨z,step,readLimit,atEntry,span,_⟩ := guard
    rw [limit] at readLimit
    cases readLimit
    obtain ⟨i,n,counter,last,lt⟩ := test
    rw [laps.limit,limit] at last
    cases last
    obtain ⟨state,facts,seen⟩ := (laps.products field.atPC before counter).1
    have read : state.scales[slot]? = some (.product scale) := by
      rw [product] at seen
      cases field.source with
      | load hit | store hit => simpa [hit,atSlot,Products.observe,product] using seen
    rw [atSlot] at address
    rw [facts.2 _ _ _ read address _ ⟨kept, atEntry⟩,UInt64.toNat_mul]
    rw [UInt64.lt_iff_toNat_lt] at lt
    have upper := Nat.mul_le_mul_right step.toNat (show i.toNat ≤ stop.toNat-1 by omega)
    have low := Nat.mod_le (i.toNat * step.toNat) (2^64)
    omega
  | shifted slot atSlot origin pitch product base kept =>
    simp only [Field.need,cover,Need.Satisfied] at guard
    obtain ⟨parent,first,width,step,last,owner,initial,bytes,stride,readLimit,nonempty,fits⟩ := guard
    rw [limit] at readLimit
    cases readLimit
    cases bytes
    obtain ⟨i,n,counter,target,member⟩ := test
    rw [laps.limit,limit] at target
    cases target
    obtain ⟨state,facts,seen⟩ := (laps.products field.atPC before counter).1
    have read : state.scales[slot]? = some (.shifted origin pitch) := by
      rw [product] at seen
      cases field.source with
      | load hit | store hit => simpa [hit,atSlot,Products.observe,product] using seen
    rw [atSlot] at address
    rw [facts.2 _ _ _ read address first step ⟨base,initial⟩ ⟨kept,stride⟩]
    have within := (ByteRanges.RowWindows.member_exact nonempty fits member).1
    have broad : parent.length.toUInt64.toNat ≤ parent.length := by
      exact Nat.mod_le _ _
    have size : field.layout.bytes.toUInt64.toNat = field.layout.bytes := by
      cases field.layout <;> rfl
    have actual : Range.extent entry field.view = parent.length := by
      obtain ⟨v,atView,rest⟩ := Result.bind_ok owner
      cases v <;> cases rest
      unfold Range.extent OwnerHeaders.header
      rw [atView]
      rfl
    omega
  | strided slot atSlot stride phase lap prefixChange fits =>
    simp [Field.need,cover,Need.Satisfied] at guard
    obtain ⟨base,atEntry,room,span⟩ := guard
    have visited := laps.active_count test control limit (Nat.le_of_lt active)
      (laps.count control limit (Nat.le_of_lt active))
    have observed := prefixChange.follow before (laps.word lap atEntry)
    rw [atSlot,observed] at address
    cases address
    have enough := FixedGroups.field_fits j (stop.toNat-start.toNat) stride.toNat phase.toNat field.layout.bytes
      (Range.extent entry field.view - base.toNat) visited fits (FixedGroups.quotient_extent _ _ _ span)
    have word : UInt64.ofNat (base.toNat+j*stride.toNat+phase.toNat) =
        UInt64.ofNat (base.toNat+j*stride.toNat) + phase := by simp [UInt64.ofNat_add]
    rw [← word,UInt64.toNat_ofNat']
    have low := Nat.mod_le (base.toNat+j*stride.toNat+phase.toNat) UInt64.size
    change (base.toNat+j*stride.toNat+phase.toNat) % UInt64.size + field.layout.bytes ≤ _
    omega

theorem Field.in_bounds (loop : Loop proc ranges) (field : Field proc ranges loop.toSpine)
    (reach : Reachable program policy root args initial proc field.pc s)
    (laps : Laps loop policy entry j current) (test : loop.active current)
    (before : Loops.Runs proc policy field.pc (loop.body.take field.ordinal) current s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (active : start.toNat < stop.toNat) (guard : field.need.Satisfied entry (stop.toNat-start.toNat))
    (address : readArg s field.index = .ok offset) : offset.toNat + field.layout.bytes ≤ Range.extent s field.view := by
  obtain ⟨_,h⟩ := reach.history
  exact Field.on_visit loop field h.toRaw laps test before control limit active guard address

end Vive.Core.CountedAccess
