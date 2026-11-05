import Vive.Core.FixedBytePlan
import Vive.Core.CopyBytes.Writes
import Vive.Core.RangeHistory

namespace Vive.Core.FixedBytes
open Reference

private structure Valid (view : Nat) (f : Facts) (s : Slots) : Prop where
  minimum : f.minimum ≤ Range.extent s view
  room : Margins.Valid f.room fun i k => Range.word s i + k ≤ Range.extent s view
  lower : Margins.Valid f.lower fun i k => k ≤ Range.word s i

private theorem empty_valid : Valid view {} s := ⟨Nat.zero_le _,by simp [Margins.Valid],by simp [Margins.Valid]⟩

private theorem intersect_right (h : Valid view b s) : Valid view (intersect a b) s :=
  ⟨Nat.le_trans (Nat.min_le_right ..) h.minimum,
   Margins.intersect_right h.room (fun _ _ _ le fit => Nat.le_trans (Nat.add_le_add_left le _) fit),
   Margins.intersect_right h.lower (fun _ _ _ le fit => Nat.le_trans le fit)⟩

private theorem preserve_sound (fit : Valid view f s)
    (effects : ∀ j, ((⟨view,j,j⟩ : Range.Rule).effect ok op).permits
      (Range.project ⟨view,j,j⟩ s) (Range.project ⟨view,j,j⟩ t)) :
    Valid view (preserve view op ok f) t := by
  unfold preserve
  dsimp only
  split
  · rename_i stable
    have len : Range.extent t view = Range.extent s view := (effects 0).1 stable
    refine ⟨by simpa [len] using fit.minimum,?_,?_⟩
    · intro j k member
      obtain ⟨old,kept⟩ := List.mem_filter.mp member
      have same : Range.word t j = Range.word s j := (effects j).2.2.1 kept
      simpa [same,len] using fit.room j k old
    · intro j k member
      obtain ⟨old,kept⟩ := List.mem_filter.mp member
      have same : Range.word t j = Range.word s j := (effects j).2.2.1 kept
      simpa [same] using fit.lower j k old
  · exact empty_valid

private theorem assign_sound (fit : Valid view f s) (bound : Range.word s j + k ≤ Range.extent s view) :
    Valid view (assignRoom f j k) s := ⟨fit.minimum,Margins.write_valid fit.room bound,fit.lower⟩

private theorem known_lower (fit : Valid view f s) (j : Nat) :
    (f.lower.lookup j).getD 0 ≤ Range.word s j := by
  cases found : f.lower.lookup j with
  | none => exact Nat.zero_le _
  | some k => exact Margins.lookup_valid (P := fun i v => v ≤ Range.word s i) fit.lower found

private theorem observe_sound (fit : Valid view f s) (bound : n ≤ Range.word s j) :
    Valid view (observe f j n) s := by
  have minimum : ((f.room.lookup j).elim f.minimum fun k => max f.minimum (n+k)) ≤ Range.extent s view := by
    cases found : f.room.lookup j with
    | none => exact fit.minimum
    | some k => exact Nat.max_le.mpr ⟨fit.minimum,Nat.le_trans (Nat.add_le_add_right bound k) (Margins.lookup_valid (P := fun i n => Range.word s i + n ≤ Range.extent s view) fit.room found)⟩
  unfold observe
  split
  · exact ⟨minimum,fit.room,fit.lower⟩
  · exact ⟨minimum,fit.room,Margins.write_valid fit.lower (Nat.max_le.mpr ⟨bound,known_lower fit j⟩)⟩

private theorem window_extent (raw : runOp policy s m (.openWindow d src first count) = .ok out)
    (ok : out.ok = true) : ∃ n, readArg s count = .ok n ∧ n.toNat ≤ Range.extent out.slots d ∧
      ∀ j, j ≠ d → out.slots[j]? = s[j]? := by
  obtain ⟨v,_,raw⟩ := Result.bind_ok raw
  obtain ⟨a,_,raw⟩ := Result.bind_ok raw
  obtain ⟨n,read,raw⟩ := Result.bind_ok raw
  dsimp only at raw
  split at raw
  · cases raw; contradiction
  · cases raw
    refine ⟨n,read,?_,fun j h => Range.set_other d _ j (by simpa using h)⟩
    by_cases h : d < s.size
    · simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,liveAt,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt h,Except.toOption]
    · simpa [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,liveAt,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self,h,Except.toOption] using Nat.le_of_lt (UInt64.toNat_lt n)

private theorem operation (fit : Valid view f s) (raw : runOp policy s m op = .ok out) :
    Valid view (transfer view op out.ok f) out.slots := by
  have keep := preserve_sound fit (fun j => Range.run_permits (⟨view,j,j⟩ : Range.Rule) raw)
  cases op with
  | openWindow d src off count =>
    cases count with
    | lit n =>
      simp only [transfer]
      split
      · rename_i test
        obtain ⟨ok,equal⟩ := Bool.and_eq_true_iff.mp test
        obtain rfl := beq_iff_eq.mp equal
        obtain ⟨_,read,extent,_⟩ := window_extent raw ok
        cases read
        exact ⟨extent,by simp [Margins.Valid],by simp [Margins.Valid]⟩
      · exact keep
    | reg i =>
      simp only [transfer]
      split
      · rename_i test
        obtain ⟨ok,equal,apart⟩ : out.ok = true ∧ d = view ∧ d ≠ i := by simpa [and_assoc] using test
        subst view
        obtain ⟨n,read,bound,same⟩ := window_extent raw ok
        have value := Range.seen read
        have kept := Range.word_eq (same i (Ne.symm apart))
        apply assign_sound
        · exact ⟨Nat.le_trans (known_lower fit i) (by simpa [value] using bound),by simp [Margins.Valid],by simp [Margins.Valid]⟩
        · simpa [kept,value] using bound
      · exact keep
  | len d src =>
    simp only [transfer]
    split
    · rename_i test
      obtain ⟨equal,diff⟩ := Bool.and_eq_true_iff.mp test
      have measured : ((⟨view,d,d⟩ : Range.Rule).effect out.ok (.len d src)).measured = true := by
        simp [Range.Rule.effect,beq_iff_eq.mp equal,bne_iff_ne.mp diff]
      apply assign_sound keep
      simpa using (Range.run_permits (⟨view,d,d⟩ : Range.Rule) raw).2.2.2.2 measured
    · exact keep
  | set d arg =>
    cases arg with
    | lit => exact keep
    | reg j =>
      simp only [transfer]
      split
      · exact keep
      · rename_i different
        cases found : f.room.lookup j with
        | none => exact keep
        | some k =>
          apply assign_sound keep
          obtain ⟨v,read,done⟩ := Result.bind_ok raw
          cases done
          have notView : d ≠ view := by simpa using different
          rw [Range.extent_eq (Range.set_other (s := s) d _ view (by simpa using Ne.symm notView))]
          exact Nat.le_trans (Nat.add_le_add_right (Range.set_word_le d v) k)
            (by simpa [Range.seen read] using Margins.lookup_valid (P := fun i n => Range.word s i + n ≤ Range.extent s view) fit.room found)
  | bin fn d a b =>
    cases fn <;> cases a <;> cases b <;> first | exact keep | skip
    case sub.reg.lit j width =>
      simp only [transfer]
      split
      · exact keep
      · rename_i admitted
        simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,Nat.not_lt] at admitted
        cases found : f.room.lookup j with
        | none => exact keep
        | some k =>
          apply assign_sound keep
          obtain ⟨v,read,more⟩ := Result.bind_ok raw
          obtain ⟨z,literal,done⟩ := Result.bind_ok more
          change Except.ok width = Except.ok z at literal
          cases literal
          cases done
          have available : width.toNat ≤ v.toNat := by
            simpa [Range.seen read] using Nat.le_trans admitted.2 (known_lower fit j)
          have set := Range.set_word_le (s := s) d ((.sub : Bin).eval v width)
          change _ ≤ (v-width).toNat at set
          rw [UInt64.toNat_sub_of_le v width (UInt64.le_iff_toNat_le.mpr available)] at set
          have before : Range.word s j + k ≤ Range.extent s view := Margins.lookup_valid (P := fun i n => Range.word s i + n ≤ Range.extent s view) fit.room found
          rw [Range.seen read] at before
          change Range.word (s.set! d (some (.word ((.sub : Bin).eval v width)))) d + (k + width.toNat) ≤ Range.extent (s.set! d (some (.word ((.sub : Bin).eval v width)))) view
          rw [Range.extent_eq (Range.set_other (s := s) d _ view (by simpa using Ne.symm admitted.1))]
          omega
  | cmp cmp a b =>
    obtain ⟨same,x,y,left,right,edge⟩ := Range.cmp_values raw
    cases a <;> cases b
    all_goals first | exact keep | skip
    case lit.reg k j =>
      apply observe_sound keep
      change Except.ok k = Except.ok x at left
      injection left with eq
      rw [same,Range.seen right,edge,← eq]
      exact IR.WordRelation.lower_sound (IR.WordRelation.flip_sound (cmp.edge_sound k y))
    case reg.lit j k =>
      apply observe_sound keep
      change Except.ok k = Except.ok y at right
      injection right with eq
      rw [same,Range.seen left,edge,← eq]
      exact IR.WordRelation.lower_sound (cmp.edge_sound x k)
  | _ => exact keep

private theorem call_preserves (fit : Valid view f s) (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid view (transfer view (.call name types args windows) ok f) t :=
  preserve_sound fit (fun _ => Range.writes same)

private theorem edge_sound (c : Certificate p) (fit : Valid c.view f s)
    (step : Reference.RawStep p policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges p c.view pc f ∧ Valid c.view out t := by
  cases step with
  | jump atPC => exact ⟨f,by simp [edges,atPC],fit⟩
  | @op m instr out yes no atPC raw =>
    refine ⟨_,?_,operation fit raw⟩
    cases h : out.ok <;> simp [edges,atPC,h]
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨transfer c.view (.call name types args (w::ws)) false f,by simp [edges,atPC],call_preserves fit (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨transfer c.view (.call name types args windows) ok f,?_,call_preserves fit (Range.call_other _ returned _)⟩
    cases ok <;> simp [edges,atPC]

private theorem Certificate.visited (c : Certificate proc) (trace : History prog policy proc start pc s) :
    ∃ f, (c.table[pc]?).join = some f ∧ Valid c.view f s := by
  exact Analysis.facts_on_visit c.closed (empty_valid (view := c.view) (s := start))
    (fun eq v => beq_iff_eq.mp eq ▸ intersect_right v) (fun v st => edge_sound c v st) (Range.history_visit trace)

private theorem Certificate.extent (c : Certificate proc) (trace : History prog policy proc start pc s)
    (hit : c.admits pc owner stop = true) : stop ≤ Range.extent s owner := by
  obtain ⟨f,found,h⟩ := c.visited trace
  obtain ⟨key,minimum⟩ := Bool.and_eq_true_iff.mp hit
  have same := beq_iff_eq.mp key
  simp only [found,Option.any_some,decide_eq_true_eq] at minimum
  exact same ▸ Nat.le_trans minimum h.minimum

/-- A fixed byte offset admitted by the plan fits the actual live view on
    every visit to the instruction, including visits in a nested call. -/
theorem Plan.byte_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc view stop = true) (live : liveAt s view = .ok (.byteView bytes)) :
    stop ≤ bytes.length := by
  obtain ⟨_,trace⟩ := reach.history
  obtain ⟨c,_,accepted⟩ := List.any_eq_true.mp hit
  simpa [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,live,Except.toOption] using c.extent trace accepted

/-- A register index is admitted only when its actual value plus the access
    width is inside the live view on every reachable visit. -/
theorem Plan.index_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admitsIndex pc view i width = true) (live : liveAt s view = .ok (.byteView bytes))
    (index : readArg s (.reg i) = .ok w) : w.toNat + width ≤ bytes.length := by
  obtain ⟨_,trace⟩ := reach.history
  obtain ⟨c,_,accepted⟩ := List.any_eq_true.mp hit
  obtain ⟨key,room⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨f,found,fit⟩ := c.visited trace
  simp only [found,Option.any_some] at room
  cases present : f.room.lookup i with
  | none => simp [present] at room
  | some margin =>
    have enough : width ≤ margin := by simpa [present] using room
    have bound := Nat.le_trans (Nat.add_le_add_left enough (Range.word s i)) (Margins.lookup_valid (P := fun j k => Range.word s j + k ≤ Range.extent s c.view) fit.room present)
    simpa [← beq_iff_eq.mp key,Range.seen index,Range.extent,OwnerHeaders.header,OwnerHeaders.tag,live,Except.toOption] using bound

theorem Plan.reference_load {k : UInt64} {layout : ByteLayout} (plan : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc owner (k.toNat+layout.bytes) = true) (live : liveAt s owner = .ok (.byteView bytes)) :
    runOp policy s m (.byteLoad dst owner (.lit k) layout) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt m k.toNat layout))),m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,live,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,readArg,Nat.not_lt.mpr (plan.byte_fits reach hit live),bind,Except.bind,pure,Except.pure]

/-- An in-range field store writes its lanes in address order. -/
theorem Plan.reference_store {k : UInt64} {layout : ByteLayout} (plan : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc owner (k.toNat+layout.bytes) = true) (live : liveAt s owner = .ok (.byteView bytes))
    (value : readArg s arg = .ok w) (fits : w ≤ layout.maxValue) :
    runOp policy s m (.byteStore owner (.lit k) arg layout) =
      .ok ⟨true,s,{m with regions := m.regions.set! bytes.region (CopyBytes.writeBytes m.regions[bytes.region]!
        (bytes.start+k.toNat) (fun lane => (w >>> (layout.shiftAt lane).toUInt64).toUInt8) layout.bytes)}⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,live,bind,Except.bind,pure,Except.pure]
  simp only [runOp,get,(show readArg s (.lit k) = .ok k from rfl),value,bind,Except.bind,
    decide_eq_false (Nat.not_lt.mpr (plan.byte_fits reach hit live)),decide_eq_false (UInt64.not_lt.mpr fits),
    Bool.false_or,Bool.false_eq_true,if_false]
  cases layout <;> simp [CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',List.range',Id.run,
    bind,pure,Except.pure,Except.bind]

/-- Removing an extent check cannot turn an oversized store into a success. -/
theorem Plan.oversized_store {k : UInt64} {layout : ByteLayout} (plan : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc owner (k.toNat+layout.bytes) = true) (live : liveAt s owner = .ok (.byteView bytes))
    (value : readArg s arg = .ok w) (large : w > layout.maxValue) :
    runOp policy s m (.byteStore owner (.lit k) arg layout) = .ok ⟨false,s,m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,live,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,(show readArg s (.lit k) = .ok k from rfl),value,Nat.not_lt.mpr (plan.byte_fits reach hit live),
    large,bind,Except.bind,pure,Except.pure]

end Vive.Core.FixedBytes
