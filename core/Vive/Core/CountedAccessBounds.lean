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

private theorem product_step (atPC : p.code[pc]? = some (.step (.bin .mul dst a b) yes no))
    (raw : RawStep p policy pc s next t) (left : readArg s a = .ok x)
    (right : readArg s b = .ok y) (read : readArg t (.reg dst) = .ok n) : n = x*y := by
  cases raw with
  | op hit executed =>
    rw [atPC] at hit
    cases hit
    simp [runOp,left,right,IR.Bin.eval,bind,Except.bind,pure,Except.pure] at executed
    cases executed
    by_cases bound : dst < s.size
    · simpa [readArg,liveAt,Array.getElem?_setIfInBounds_self_of_lt bound,bind,Except.bind,pure,Except.pure] using read.symm
    · have absent : (s.setIfInBounds dst (some (.word (x*y))))[dst]? = none :=
        by simp [getElem?_eq_none_iff, Nat.le_of_not_gt bound]
      simp [readArg,liveAt,absent,bind,Except.bind] at read
  | scheduled hit observed => rw [atPC] at hit; cases hit; cases observed
  | denied hit why => rw [atPC] at hit; cases hit; cases why
  | jump hit | windowRefused hit | call hit => rw [atPC] at hit; cases hit

private theorem singleton (raw : RawStep p policy pc s next t) : Loops.Runs p policy next [pc] s t :=
  .step raw .done

private def Products.holds (state : Products) (i : Nat) (x : UInt64) (scale : Arg) (y : UInt64) (s : Slots) :=
  (state.counter → readArg s (.reg i) = .ok x) ∧
    ∀ d n, state.scales[d]? = some scale → readArg s (.reg d) = .ok n → n = x*y

private theorem Products.order (hit : factor i a b = some k) :
    (a = .reg i ∧ b = k) ∨ (b = .reg i ∧ a = k) := by
  unfold factor at hit
  split at hit <;> simp_all

private theorem Products.assigned (hit : assignment i op = some k)
    (writes : Range.writtenSlots true op = some [d]) :
    ∃ a b, op = .bin .mul d a b ∧ factor i a b = some k := by
  unfold assignment at hit
  split at hit
  · simp [Range.writtenSlots] at writes
    subst d
    exact ⟨_,_,rfl,hit⟩
  · contradiction

private theorem Products.advance (raw : RawStep p policy pc s target t)
    (h : Products.holds state i x k y s) (stride : readArg s k = .ok y) :
    (state.next i p.code[pc]?).holds i x k y t := by
  obtain ⟨ok,_,unchanged,_⟩ := FixedGroups.raw_edge raw
  unfold next
  split
  · rename_i _ jump
    have kept : ∀ j, t[j]? = s[j]? := fun j => unchanged j (by simp [FixedGroups.untouched,jump])
    exact ⟨fun live => (readArg_reg_congr (kept i)).trans (h.1 live),
      fun j n found read => h.2 j n found ((readArg_reg_congr (kept j)).symm.trans read)⟩
  · rename_i op yes no atPC
    have kept : ∀ j, Range.preservesSlot j op → t[j]? = s[j]? := by
      intro j keep
      obtain ⟨changed,known,apart⟩ := Range.preservesSlot_on_edge keep ok
      exact unchanged j (by simp [FixedGroups.untouched,atPC,known,apart])
    split
    · rename_i writes
      have all : ∀ j, t[j]? = s[j]? := fun j => kept j (by simp [Range.preservesSlot,writes])
      exact ⟨fun live => (readArg_reg_congr (all i)).trans (h.1 live),
        fun j n found read => h.2 j n found ((readArg_reg_congr (all j)).symm.trans read)⟩
    · rename_i d writes
      have away : ∀ j, j ≠ d → t[j]? = s[j]? := fun j different =>
        kept j (by simp [Range.preservesSlot,writes,different])
      constructor
      · intro live
        simp only [Bool.and_eq_true,bne_iff_ne] at live
        exact (readArg_reg_congr (away i live.2)).trans (h.1 live.1)
      · intro j n found read
        dsimp only at found
        by_cases same : d = j
        · subst j
          split at found
          · rename_i f equation
            split at found
            · rename_i live
              simp at found
              subst f
              obtain ⟨a,b,rfl,hit⟩ := assigned equation writes
              rcases order hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact product_step atPC raw (h.1 live) stride read
              · exact (product_step atPC raw stride (h.1 live) read).trans (UInt64.mul_comm _ _)
            · simp at found
          · simp at found
        · apply h.2 j n _ ((readArg_reg_congr (away j (Ne.symm same))).symm.trans read)
          split at found <;> (try split at found) <;>
            simpa [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,same] using found
    · simp [holds]
  · simp [holds]

private theorem Products.prefix {pcs : List Nat} {j : Nat} (atPC : pcs[j]? = some pc)
    (ran : Loops.Runs p policy pc (pcs.take j) s t)
    (stable : Loops.keepsArg p pc (pcs.take j) k)
    (h : Products.holds state i x k y s) (stride : readArg s k = .ok y) :
    ∃ last : Products, last.holds i x k y t ∧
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
        have one := singleton raw
        have next := advance raw h stride
        cases k with
        | lit => exact ih atPC tail rfl next stride
        | reg slot =>
          obtain ⟨first,kept⟩ := Bool.and_eq_true_iff.mp stable
          exact ih atPC tail kept next ((readArg_reg_congr (one.kept (by simpa [Loops.keeps] using first))).trans stride)

private theorem Laps.products {loop : Loop p ranges} (laps : Laps loop policy entry j current) (atPC : loop.body[o]? = some pc)
    (ran : Loops.Runs p policy pc (loop.body.take o) current s)
    (counter : readArg current (.reg loop.index) = .ok x) (factor : readArg entry k = .ok y)
    (kept : Loops.keepsArg p loop.head loop.body k) :
    (∃ state : Products, state.holds loop.index x k y s ∧
      state.observe loop.index p.code[pc]? = ((CountedAccess.products loop.toSpine)[o]?).join) ∧
    readArg s k = .ok y := by
  have stride : readArg current k = .ok y := by
    cases k with
    | lit => exact factor
    | reg => exact (readArg_reg_congr (laps.kept kept)).trans factor
  have stable : Loops.keepsArg p pc (loop.body.take o) k := by
    cases k with
    | lit => rfl
    | reg => exact Loops.keeps_take atPC kept
  have initial : Products.holds {} loop.index x k y current := by simp [Products.holds,counter]
  exact ⟨by simpa [CountedAccess.products] using Products.prefix atPC ran stable initial stride,
    (ran.keptArg stable).trans stride⟩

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
  have found : ∃ k, ((products loop.toSpine)[o]?).join = some k ∧ scales.contains k := by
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
        | some k => exact ⟨k,rfl,by simpa [h,scales] using hit⟩
  obtain ⟨k,observed,known⟩ := found
  unfold scales at known
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap] at known
  obtain ⟨field,member,scale⟩ := known
  have fitted := fits field member
  cases cover : field.coverage with
  | fixed | strided => simp [Field.scale?,cover] at scale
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
    obtain ⟨⟨state,facts,seen⟩,value⟩ := laps.products atPC ran counter factor kept
    rw [code,observed] at seen
    simp only [Products.observe] at seen
    split at seen <;> try contradiction
    rename_i unchanged
    have current := facts.1 unchanged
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
    obtain ⟨state,facts,seen⟩ := (laps.products field.atPC before counter atEntry kept).1
    have read : state.scales[slot]? = some scale := by
      rw [product] at seen
      cases field.source with
      | load hit | store hit => simpa [hit,atSlot,Products.observe,product] using seen
    rw [atSlot] at address
    rw [facts.2 slot offset read address,UInt64.toNat_mul]
    rw [UInt64.lt_iff_toNat_lt] at lt
    have upper := Nat.mul_le_mul_right step.toNat (show i.toNat ≤ stop.toNat-1 by omega)
    have low := Nat.mod_le (i.toNat * step.toNat) (2^64)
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
