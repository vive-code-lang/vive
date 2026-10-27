import Vive.Values.FixedBytePlan
import Vive.Values.CopyBytes
import Vive.Values.RangeReference
import Vive.Values.ReferenceHistory

namespace Vive.Values.FixedBytes
open Reference

private def Valid (view : Nat) (f : Facts) (s : Slots) : Prop :=
  f.minimum ≤ Range.extent s view ∧
  ∀ j ∈ f.measured, Range.word s j ≤ Range.extent s view

private theorem empty_valid : Valid view {} s := ⟨Nat.zero_le _,by simp⟩

private theorem intersect_right (h : Valid view b s) : Valid view (intersect a b) s :=
  ⟨Nat.le_trans (Nat.min_le_right ..) h.1,fun j mem =>
    h.2 j (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)⟩

private theorem preserve_sound (fit : Valid view f s)
    (effects : ∀ j, ((⟨view,j,j⟩ : Range.Rule).effect ok op).permits
      (Range.project ⟨view,j,j⟩ s) (Range.project ⟨view,j,j⟩ t)) :
    Valid view (preserve view op ok f) t := by
  unfold preserve
  dsimp only
  split
  · rename_i stable
    have len : Range.extent t view = Range.extent s view := (effects 0).1 stable
    refine ⟨by simpa [len] using fit.1,?_⟩
    intro j member
    obtain ⟨old,kept⟩ := List.mem_filter.mp member
    have same : Range.word t j = Range.word s j := (effects j).2.2.1 kept
    rw [same,len]
    exact fit.2 j old
  · exact empty_valid

private theorem insert_measured (fit : Valid view f s) (word : Range.word s j ≤ Range.extent s view) :
    Valid view {f with measured := f.measured.insert j} s := by
  refine ⟨fit.1,fun k mem => ?_⟩
  rcases List.mem_insert_iff.mp mem with rfl | old
  · exact word
  · exact fit.2 k old

private theorem observe_sound (fit : Valid view f s) (bound : n ≤ Range.word s j) :
    Valid view (observe f j n) s := by
  unfold observe
  split
  · rename_i member
    exact ⟨Nat.max_le.mpr ⟨fit.1,Nat.le_trans bound (fit.2 j (List.contains_iff_mem.mp member))⟩,fit.2⟩
  · exact fit

private theorem literal_left (cmp : Cmp) (k v : UInt64) :
    threshold cmp true (cmp.eval k v) k.toNat ≤ v.toNat := by
  cases cmp with
  | eq => by_cases h : k = v <;> simp [Cmp.eval,threshold,h]
  | lt =>
    by_cases h : k < v
    · simpa [Cmp.eval,threshold,h] using (UInt64.lt_iff_toNat_lt.mp h)
    · simp [Cmp.eval,threshold,h]
  | le =>
    by_cases h : k ≤ v
    · simpa [Cmp.eval,threshold,h] using (UInt64.le_iff_toNat_le.mp h)
    · simp [Cmp.eval,threshold,h]

private theorem literal_right (cmp : Cmp) (k v : UInt64) :
    threshold cmp false (cmp.eval v k) k.toNat ≤ v.toNat := by
  cases cmp with
  | eq => by_cases h : v = k <;> simp [Cmp.eval,threshold,h]
  | lt =>
    by_cases h : v < k
    · simp [Cmp.eval,threshold,h]
    · have ordered : k.toNat ≤ v.toNat := Nat.le_of_not_gt (fun lt => h (UInt64.lt_iff_toNat_lt.mpr lt))
      simpa [Cmp.eval,threshold,h] using ordered
  | le =>
    by_cases h : v ≤ k
    · simp [Cmp.eval,threshold,h]
    · have ordered : k.toNat < v.toNat := Nat.lt_of_not_ge (fun le => h (UInt64.le_iff_toNat_le.mpr le))
      simpa [Cmp.eval,threshold,h] using ordered

private theorem cmp_values (raw : runOp policy s m (.cmp cmp a b) = .ok out) :
    out.slots = s ∧ ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ out.ok = cmp.eval x y := by
  obtain ⟨x,left,more⟩ := bind_ok raw
  obtain ⟨y,right,done⟩ := bind_ok more
  cases done
  exact ⟨rfl,x,y,left,right,rfl⟩

private theorem operation (fit : Valid view f s) (raw : runOp policy s m op = .ok out) :
    Valid view (transfer view op out.ok f) out.slots := by
  have keep := preserve_sound fit (fun j => Range.run_permits (⟨view,j,j⟩ : Range.Rule) raw)
  cases op with
  | len d src =>
    simp only [transfer]
    split
    · rename_i test
      obtain ⟨equal,diff⟩ := Bool.and_eq_true_iff.mp test
      have measured : ((⟨view,d,d⟩ : Range.Rule).effect out.ok (.len d src)).measured = true := by
        simp [Range.Rule.effect,beq_iff_eq.mp equal,bne_iff_ne.mp diff]
      exact insert_measured keep ((Range.run_permits (⟨view,d,d⟩ : Range.Rule) raw).2.2.2.2 measured)
    · exact keep
  | set d arg =>
    cases arg with
    | lit => exact keep
    | reg j =>
      simp only [transfer]
      split
      · rename_i test
        obtain ⟨diff,old⟩ := Bool.and_eq_true_iff.mp test
        apply insert_measured keep
        obtain ⟨v,read,done⟩ := bind_ok raw
        cases done
        rw [Range.extent_eq (Range.set_other (s := s) d _ view (by simpa using Ne.symm (bne_iff_ne.mp diff)))]
        exact Nat.le_trans (Range.set_word_le d v) (by simpa [Range.seen read] using fit.2 j (List.contains_iff_mem.mp old))
      · exact keep
  | cmp cmp a b =>
    obtain ⟨same,x,y,left,right,edge⟩ := cmp_values raw
    cases a <;> cases b
    all_goals first | exact keep | skip
    case lit.reg k j =>
      apply observe_sound keep
      change Except.ok k = Except.ok x at left
      injection left with eq
      rw [same,Range.seen right,edge,← eq]
      exact literal_left cmp k y
    case reg.lit j k =>
      apply observe_sound keep
      change Except.ok k = Except.ok y at right
      injection right with eq
      rw [same,Range.seen left,edge,← eq]
      exact literal_right cmp k x
  | _ => exact keep

private theorem call_preserves (fit : Valid view f s) (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid view (transfer view (.call name types args windows) ok f) t :=
  preserve_sound fit (fun _ => Range.writes same)

private theorem edge_sound (c : Certificate p) (fit : Valid c.view f s)
    (step : Range.RawStep p policy pc s dst t) :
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

private theorem history_visit (h : History prog policy proc start pc s) :
    Optimize.Visit (Range.RawStep proc policy) start pc s := by
  induction h with
  | entry => exact .entry
  | jump _ atPC ih => exact .next ih (.jump atPC)
  | op _ atPC raw ih => exact .next ih (.op atPC raw)
  | windowRefused _ atPC _ ih => exact .next ih (.windowRefused atPC)
  | call _ atPC _ _ _ _ ih _ => exact .next ih (.call atPC _ _)

private theorem Certificate.extent (c : Certificate proc) (trace : History prog policy proc start pc s)
    (hit : c.admits pc owner stop = true) : stop ≤ Range.extent s owner := by
  obtain ⟨f,found,h⟩ := Optimize.facts_on_visit c.closed (empty_valid (view := c.view) (s := start))
    (fun eq v => beq_iff_eq.mp eq ▸ intersect_right v) (fun v e => edge_sound c v e) (history_visit trace)
  change (c.table[pc]?).join = some f at found
  obtain ⟨key,minimum⟩ := Bool.and_eq_true_iff.mp hit
  have same := beq_iff_eq.mp key
  simp only [found,Option.any_some,decide_eq_true_eq] at minimum
  exact same ▸ Nat.le_trans minimum h.1

/-- A fixed byte offset admitted by the plan fits the actual live view on
    every visit to the instruction, including visits in a nested call. -/
theorem Plan.byte_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc view stop = true) (live : liveAt s view = .ok (.byteView bytes)) :
    stop ≤ bytes.length := by
  obtain ⟨_,trace⟩ := reach.history
  obtain ⟨c,_,accepted⟩ := List.any_eq_true.mp hit
  simpa [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,live,Except.toOption] using c.extent trace accepted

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

end Vive.Values.FixedBytes
