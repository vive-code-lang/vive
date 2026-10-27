import Vive.Values.RemainingPlan
import Vive.Values.RangeReference
import Vive.Values.ReferenceHistory

/-! Connect the selected accesses to executions of the reference machine. -/
namespace Vive.Values.Remaining

open Vive.Values.Remaining (Action join preserve intersect keptBounds boundedAfter zeroAssigned)
open Reference

private structure Valid (r : Rule) (f : Facts) (s : Slots) : Prop where
  cap : f.cap = true → Range.word s r.limit ≤ Range.extent s r.view
  ordered : f.ordered = true → Range.word s r.index ≤ Range.word s r.limit
  room : f.room = true → Range.word s r.index + Range.word s r.room ≤ Range.word s r.limit
  wide : f.wide = true → Range.word s r.index + r.width ≤ Range.word s r.limit
  one : f.one = true → Range.word s r.index < Range.word s r.limit

private theorem join_right (h : Valid r b s) : Valid r (join a b) s :=
  ⟨fun v => h.cap (Bool.and_eq_true_iff.mp v).2, fun v => h.ordered (Bool.and_eq_true_iff.mp v).2,
   fun v => h.room (Bool.and_eq_true_iff.mp v).2, fun v => h.wide (Bool.and_eq_true_iff.mp v).2,
   fun v => h.one (Bool.and_eq_true_iff.mp v).2⟩

private theorem preserve_sound (h : Valid r f s)
    (hx : i.permits (Range.project r.cursor s) (Range.project r.cursor t))
    (hm : m.permits (Range.project r.margin s) (Range.project r.margin t)) :
    Valid r (preserve f i m) t := by
  obtain ⟨extent,index,limit,compared,measured⟩ := hx
  obtain ⟨_,margin,_,_,_⟩ := hm
  simp only [Range.project,Rule.cursor,Rule.margin] at extent index limit compared measured margin
  constructor
  · intro v
    rcases Bool.or_eq_true_iff.mp v with fresh | keep
    · exact measured fresh
    · obtain ⟨⟨e,n⟩,old⟩ := (Bool.and_eq_true_iff.mp keep).imp_left Bool.and_eq_true_iff.mp
      rw [limit n, extent e]
      exact h.cap old
  · intro v
    obtain ⟨⟨x,n⟩,old⟩ := (Bool.and_eq_true_iff.mp v).imp_left Bool.and_eq_true_iff.mp
    rw [index x,limit n]
    exact h.ordered old
  · intro v
    obtain ⟨inner,old⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨pair,left⟩ := Bool.and_eq_true_iff.mp inner
    obtain ⟨x,n⟩ := Bool.and_eq_true_iff.mp pair
    rw [index x,margin left,limit n]
    exact h.room old
  · intro v
    obtain ⟨⟨x,n⟩,old⟩ := (Bool.and_eq_true_iff.mp v).imp_left Bool.and_eq_true_iff.mp
    rw [index x,limit n]
    exact h.wide old
  · intro v
    rcases Bool.or_eq_true_iff.mp v with fresh | keep
    · exact compared fresh
    · obtain ⟨⟨x,n⟩,old⟩ := (Bool.and_eq_true_iff.mp keep).imp_left Bool.and_eq_true_iff.mp
      rw [index x,limit n]
      exact h.one old

private theorem word_after {s : Slots} (w : UInt64) (different : d ≠ i) :
    Range.word (s.set! d (some (.word w))) i = Range.word s i :=
  Range.word_eq (Range.set_other d _ i (by simpa using Ne.symm different))

private theorem comparison (raw : runOp policy s m (.cmp fn a b) = .ok out) :
    out.slots = s ∧ ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ out.ok = fn.eval x y := by
  obtain ⟨x,left,more⟩ := bind_ok raw
  obtain ⟨y,right,done⟩ := bind_ok more
  cases done
  exact ⟨rfl,x,y,left,right,rfl⟩

private def Bounded (view : Nat) (bounds : List Nat) (s : Slots) :=
  ∀ j ∈ bounds, Range.word s j ≤ Range.extent s view

private theorem bounded_insert (keep : Bounded view bounds s)
    (fresh : Range.word s j ≤ Range.extent s view) : Bounded view (bounds.insert j) s := by
  intro k member
  rcases List.mem_insert_iff.mp member with rfl | old
  · exact fresh
  · exact keep k old

private theorem kept_operation (h : Bounded view bounds s) (raw : runOp policy s m op = .ok out) :
    Bounded view (keptBounds view bounds out.ok op) out.slots := by
  unfold keptBounds
  cases known : Range.writtenSlots out.ok op with
  | none => simp [Bounded]
  | some changed =>
    simp only [known]
    split
    · simp [Bounded]
    · rename_i stable
      intro j member
      obtain ⟨old,unwritten⟩ := List.mem_filter.mp member
      have untouched : j ∉ changed := by simpa [List.contains_iff_mem] using unwritten
      obtain ⟨len,idx,_,_,_⟩ := Range.run_permits (⟨view,j,j⟩ : Range.Rule) raw
      have sameLen : (Range.Rule.effect ⟨view,j,j⟩ out.ok op).sameLength = true := by
        cases op <;> simp_all [Range.Rule.effect,Range.Rule.writes,Range.writtenSlots,List.contains_iff_mem]
      have sameIdx : (Range.Rule.effect ⟨view,j,j⟩ out.ok op).sameIndex = true := by
        cases op <;> simp_all [Range.Rule.effect,Range.Rule.writes,Range.writtenSlots,List.contains_iff_mem]
      simp only [Range.project] at len idx
      rw [idx sameIdx,len sameLen]
      exact h j old

private theorem bounded_operation (h : Bounded view bounds s) (raw : runOp policy s m op = .ok out) :
    Bounded view (boundedAfter view bounds out.ok op) out.slots := by
  have keep := kept_operation h raw
  cases op with
  | len d src =>
    simp only [boundedAfter]
    split
    · rename_i used
      obtain ⟨source,different⟩ := Bool.and_eq_true_iff.mp used
      have source := beq_iff_eq.mp source
      have different := bne_iff_ne.mp different
      subst src
      apply bounded_insert keep
      obtain ⟨n,read,done⟩ := bind_ok raw
      cases done
      rw [Range.extent_eq (Range.set_other (s := s) d _ view (by simpa using Ne.symm different))]
      exact Nat.le_trans (Range.set_word_le d _) (Range.measured_le read)
    · exact keep
  | set d arg =>
    cases arg with
    | lit => exact keep
    | reg src =>
      simp only [boundedAfter]
      split
      · rename_i used
        obtain ⟨different,source⟩ := Bool.and_eq_true_iff.mp used
        have different := bne_iff_ne.mp different
        apply bounded_insert keep
        obtain ⟨v,read,done⟩ := bind_ok raw
        cases done
        rw [Range.extent_eq (Range.set_other (s := s) d _ view (by simpa using Ne.symm different))]
        exact Nat.le_trans (Range.set_word_le d _) (by simpa [Range.seen read] using h src (List.contains_iff_mem.mp source))
      · exact keep
  | cmp fn a b =>
    cases fn <;> cases a <;> cases b <;> try exact keep
    rename_i a b
    obtain ⟨same,x,y,rx,ry,result⟩ := comparison raw
    simp only [boundedAfter]
    cases taken : out.ok
    · simp only [Bool.false_eq_true,if_false]
      split
      · rename_i used
        apply bounded_insert keep
        have order : ¬x < y := of_decide_eq_false (result.symm.trans taken)
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp order)
        rw [same,Range.seen ry]
        exact Nat.le_trans le (by simpa [Range.seen rx] using h a (List.contains_iff_mem.mp used))
      · exact keep
    · simp only [if_true]
      split
      · rename_i used
        apply bounded_insert keep
        have lt : x < y := of_decide_eq_true (result.symm.trans taken)
        rw [same,Range.seen rx]
        exact Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))
          (by simpa [Range.seen ry] using h b (List.contains_iff_mem.mp used))
      · exact keep
  | _ => exact keep

private theorem bounded_call (h : Bounded view bounds s)
    (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Bounded view (boundedAfter view bounds ok (.call name types args windows)) t := by
  change Bounded view (if view ∈ args then [] else bounds.filter (!args.contains ·)) t
  split
  · simp [Bounded]
  · rename_i stable
    intro j member
    obtain ⟨old,unwritten⟩ := List.mem_filter.mp member
    have untouched : j ∉ args := by simpa [List.contains_iff_mem] using unwritten
    rw [Range.word_eq (same j untouched),Range.extent_eq (same view stable)]
    exact h j old

private theorem zero_operation {r : Rule} (h : zero = true → Range.word s r.index = 0)
    (raw : runOp policy s m op = .ok out) :
    r.zeroAfter zero out.ok op = true → Range.word out.slots r.index = 0 := by
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with fresh | kept
  · cases op <;> simp only [zeroAssigned] at fresh <;> try contradiction
    case set d a =>
      cases a with
      | reg => contradiction
      | lit w =>
        obtain ⟨dest,value⟩ := Bool.and_eq_true_iff.mp fresh
        have dest := beq_iff_eq.mp dest
        have value := beq_iff_eq.mp value
        subst d; subst w
        obtain ⟨v,read,done⟩ := bind_ok raw
        change Except.ok 0 = _ at read
        cases read; cases done
        exact Nat.le_zero.mp (Range.set_word_le (s := s) r.index 0)
  · obtain ⟨stable,old⟩ := Bool.and_eq_true_iff.mp kept
    obtain ⟨_,same,_,_,_⟩ := Range.run_permits r.cursor raw
    simp only [Range.project,Rule.cursor] at same
    rw [same stable]
    exact h old

private theorem zero_call {r : Rule} (h : zero = true → Range.word s r.index = 0)
    (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    r.zeroAfter zero ok (.call name types args windows) = true → Range.word t r.index = 0 := by
  intro hit
  have kept : (!args.contains r.index && zero) = true := hit
  obtain ⟨stable,old⟩ := Bool.and_eq_true_iff.mp kept
  have untouched : r.index ∉ args := by simpa [List.contains_iff_mem] using stable
  rw [Range.word_eq (same _ untouched)]
  exact h old

private structure Observed (r : Rule) (f : Observations) (s : Slots) : Prop where
  remaining : Valid r f.remaining s
  bounded : Bounded r.view f.bounded s
  cursorZero : f.cursorZero = true → Range.word s r.index = 0

private theorem refresh_sound (h : Observed r f s) : Valid r (r.refresh f) s := by
  refine ⟨?_,?_,h.remaining.room,h.remaining.wide,h.remaining.one⟩
  · intro hit
    rcases Bool.or_eq_true_iff.mp hit with old | fresh
    · exact h.remaining.cap old
    · exact h.bounded _ (List.contains_iff_mem.mp fresh)
  · intro hit
    rcases Bool.or_eq_true_iff.mp hit with old | zero
    · exact h.remaining.ordered old
    · rw [h.cursorZero zero]
      exact Nat.zero_le _

private theorem intersect_right (h : Observed r b s) : Observed r (intersect a b) s := by
  refine ⟨join_right h.remaining,?_,fun hit => h.cursorZero (Bool.and_eq_true_iff.mp hit).2⟩
  intro j member
  exact h.bounded j (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private theorem normalize_sound (h : Observed r f s) : Observed r (r.normalize f) s :=
  ⟨refresh_sound h,h.bounded,h.cursorZero⟩

private theorem action_sound (r : Rule) (distinct : [r.view,r.index,r.limit,r.room].Nodup)
    (h : Valid r f s) (which : Action r op ok) (ran : runOp policy s m op = .ok out)
    (taken : out.ok = ok) (keep : Valid r base out.slots) : Valid r (which.apply r base f) out.slots := by
  have ineq : r.index ≠ r.limit := by simp [List.nodup_cons] at distinct; exact distinct.2.1.1
  have roomIndex : r.room ≠ r.index := by simp [List.nodup_cons] at distinct; exact Ne.symm distinct.2.1.2
  have roomLimit : r.room ≠ r.limit := by simp [List.nodup_cons] at distinct; exact Ne.symm distinct.2.2
  cases which with
  | keep => exact keep
  | zero =>
    refine ⟨keep.cap,fun _ => ?_,keep.room,keep.wide,keep.one⟩
    obtain ⟨v,read,done⟩ := bind_ok ran
    change Except.ok 0 = _ at read
    cases read; cases done
    exact Nat.le_trans (Range.set_word_le (s := s) r.index 0) (Nat.zero_le _)
  | difference =>
    refine ⟨keep.cap,keep.ordered,fun checked => ?_,keep.wide,keep.one⟩
    obtain ⟨n,rn,more⟩ := bind_ok ran
    obtain ⟨i,ri,done⟩ := bind_ok more
    cases done
    have ordered := h.ordered checked
    have wi := Range.seen ri; have wn := Range.seen rn
    rw [wi,wn] at ordered
    have dv := Range.set_word_le (s := s) r.room (Bin.sub.eval n i)
    change _ ≤ (n-i).toNat at dv
    rw [UInt64.toNat_sub_of_le n i (UInt64.le_iff_toNat_le.mpr ordered)] at dv
    rw [word_after _ roomIndex,word_after _ roomLimit,wi,wn]
    change i.toNat + Range.word (s.set! r.room (some (.word (Bin.sub.eval n i)))) r.room ≤ n.toNat
    omega
  | bump k _ =>
    refine ⟨keep.cap,fun checked => ?_,keep.room,keep.wide,keep.one⟩
    obtain ⟨i,ri,more⟩ := bind_ok ran
    obtain ⟨added,rk,done⟩ := bind_ok more
    change Except.ok k = _ at rk
    cases rk; cases done
    have wi := Range.seen ri
    have bound : i.toNat + k.toNat ≤ Range.word s r.limit := by
      rcases Bool.or_eq_true_iff.mp checked with hit | hit
      · obtain ⟨width,old⟩ := Bool.and_eq_true_iff.mp hit
        rw [beq_iff_eq.mp width,← wi]
        exact h.wide old
      · obtain ⟨one,old⟩ := Bool.and_eq_true_iff.mp hit
        have same := beq_iff_eq.mp one
        have lt := h.one old
        rw [same]
        change i.toNat + 1 ≤ _
        omega
    rw [word_after _ ineq]
    apply Nat.le_trans (Range.set_word_le (s := s) r.index (Bin.add.eval i k))
    simp only [Bin.eval,UInt64.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) bound
  | atLeast k eq =>
    obtain ⟨same,x,y,rx,ry,result⟩ := comparison ran
    change Except.ok k = _ at rx; cases rx
    have cmp : k.toNat ≤ y.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (taken ▸ result.symm))
    refine ⟨keep.cap,keep.ordered,keep.room,fun good => ?_,keep.one⟩
    rcases Bool.or_eq_true_iff.mp good with old | enough
    · exact keep.wide old
    · rw [same,← eq]
      have margin := h.room enough
      rw [Range.seen ry] at margin
      omega
  | notBelow k eq =>
    obtain ⟨same,x,y,rx,ry,result⟩ := comparison ran
    change Except.ok k = _ at ry; cases ry
    have cmp : ¬x < k := of_decide_eq_false (taken ▸ result.symm)
    have ord := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp cmp)
    refine ⟨keep.cap,keep.ordered,keep.room,fun good => ?_,keep.one⟩
    rcases Bool.or_eq_true_iff.mp good with old | enough
    · exact keep.wide old
    · rw [same,← eq]
      have margin := h.room enough
      rw [Range.seen rx] at margin
      omega
  | unequal =>
    obtain ⟨same,x,y,rx,ry,result⟩ := comparison ran
    have test : (x == y) = false := result.symm.trans taken
    have ne : x.toNat ≠ y.toNat := fun e => (beq_eq_false_iff_ne.mp test) (UInt64.toNat_inj.mp e)
    refine ⟨keep.cap,keep.ordered,keep.room,keep.wide,fun good => ?_⟩
    rcases Bool.or_eq_true_iff.mp good with old | order
    · exact keep.one old
    · have le := h.ordered order
      rw [same,Range.seen rx,Range.seen ry]
      rw [Range.seen rx,Range.seen ry] at le
      omega
  | ordered =>
    obtain ⟨same,x,y,rx,ry,result⟩ := comparison ran
    have le : x ≤ y := of_decide_eq_true (result.symm.trans taken)
    refine ⟨keep.cap,fun _ => ?_,keep.room,keep.wide,keep.one⟩
    rw [same,Range.seen rx,Range.seen ry]
    exact UInt64.le_iff_toNat_le.mp le

private theorem operation (distinct : [r.view,r.index,r.limit,r.room].Nodup)
    (h : Valid r f s) (raw : runOp policy s m op = .ok out) :
    Valid r (r.transfer op out.ok f) out.slots :=
  action_sound r distinct h (r.action op out.ok) raw rfl
    (preserve_sound h (Range.run_permits r.cursor raw) (Range.run_permits r.margin raw))

private theorem call_preserves (h : Valid r f s) (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid r (r.transfer (.call name types args windows) ok f) t := by
  change Valid r (preserve f (r.cursor.writes args) (r.margin.writes args)) t
  exact preserve_sound h (Range.writes same) (Range.writes same)

private theorem advance_operation (distinct : [r.view,r.index,r.limit,r.room].Nodup)
    (h : Observed r f s) (raw : runOp policy s m op = .ok out) :
    Observed r (r.advance op out.ok f) out.slots :=
  normalize_sound ⟨operation distinct (refresh_sound h) raw,bounded_operation h.bounded raw,
    zero_operation h.cursorZero raw⟩

private theorem advance_call (h : Observed r f s) (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Observed r (r.advance (.call name types args windows) ok f) t :=
  normalize_sound ⟨call_preserves (name := name) (types := types) (windows := windows) (ok := ok)
    (refresh_sound h) same,
    bounded_call (name := name) (types := types) (windows := windows) (ok := ok) h.bounded same,
    zero_call (name := name) (types := types) (windows := windows) (ok := ok) h.cursorZero same⟩

private theorem edge_valid (c : Certificate p) (fit : Observed c.rule f s)
    (step : Range.RawStep p policy pc s dst t) :
    ∃ out, (dst,out) ∈ c.rule.edges p pc f ∧ Observed c.rule out t := by
  cases step with
  | jump atPC => exact ⟨f,by simp [Rule.edges,atPC],fit⟩
  | @op m instr out yes no atPC executed =>
    refine ⟨c.rule.advance instr out.ok f,?_,advance_operation c.distinct fit executed⟩
    cases h : out.ok <;> simp [Rule.edges,atPC,h]
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨c.rule.advance (.call name types args (w :: ws)) false f,by simp [Rule.edges,atPC],
      advance_call fit (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨c.rule.advance (.call name types args windows) ok f,?_,
      advance_call fit (Range.call_other _ returned args)⟩
    cases ok <;> simp [Rule.edges,atPC]

private theorem history_visit (h : History prog policy proc start pc s) :
    Optimize.Visit (Range.RawStep proc policy) start pc s := by
  induction h with
  | entry => exact .entry
  | jump _ atPC ih => exact .next ih (.jump atPC)
  | op _ atPC raw ih => exact .next ih (.op atPC raw)
  | windowRefused _ atPC _ ih => exact .next ih (.windowRefused atPC)
  | call _ atPC _ _ _ _ ih _ => exact .next ih (.call atPC _ _)

private theorem Certificate.extent (c : Certificate p) (trace : History prog policy p start pc s)
    (admit : c.admits pc view i width = true) : Range.word s i + width ≤ Range.extent s view := by
  have init : Observed c.rule {} start := ⟨by constructor <;> simp,by simp [Bounded],by simp⟩
  obtain ⟨facts,found,h⟩ := Optimize.facts_on_visit c.closed init
    (fun eq v => beq_iff_eq.mp eq ▸ intersect_right v) (fun v e => edge_valid c v e) (history_visit trace)
  change (c.table[pc]?).join = some facts at found
  have h := refresh_sound h
  simp only [Certificate.admits,found,Option.any_some,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq] at admit
  obtain ⟨⟨rfl,rfl⟩,cap,wide | one⟩ := admit
  · obtain ⟨rfl,v⟩ := wide
    exact Nat.le_trans (h.wide v) (h.cap cap)
  · obtain ⟨rfl,v⟩ := one
    exact Nat.le_trans (h.one v) (h.cap cap)

/-- Every dynamically indexed read or write admitted by this plan fits the
    real borrowed byte view at that reference-machine instruction. -/
theorem Plan.byte_fits {layout : ByteLayout} (p : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (admit : p.admits pc owner index layout.bytes = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v) :
    v.toNat + layout.bytes ≤ bytes.length := by
  obtain ⟨_,trace⟩ := reach.history
  cases index with
  | lit => contradiction
  | reg i =>
    obtain ⟨c,_,hit⟩ := List.any_eq_true.mp admit
    have bound := c.extent trace hit
    simpa [Range.seen read,Range.extent,OwnerHeaders.header,OwnerHeaders.tag,view,Except.toOption] using bound

theorem Plan.reference_load {layout : ByteLayout} (p : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (admit : p.admits pc owner index layout.bytes = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v) :
    runOp policy s m (.byteLoad dst owner index layout) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt m v.toNat layout))),m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,read,Nat.not_lt.mpr (p.byte_fits reach admit view read),bind,Except.bind,pure,Except.pure]

/-- A value wider than the element still refuses with the exact incoming memory. -/
theorem Plan.oversized_store {layout : ByteLayout} (p : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (admit : p.admits pc owner index layout.bytes = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v)
    (value : readArg s a = .ok w) (large : w > layout.maxValue) :
    runOp policy s m (.byteStore owner index a layout) = .ok ⟨false,s,m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,read,value,Nat.not_lt.mpr (p.byte_fits reach admit view read),large,bind,Except.bind,pure,Except.pure]

end Vive.Values.Remaining
