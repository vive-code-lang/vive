import Vive.Core.Remaining.Certificate
import Vive.Core.RangeHistory

/-! Connect the selected accesses to executions of the reference machine. -/
namespace Vive.Core.Remaining

open Vive.Core.Remaining (Action join preserve intersect keptBounds boundedAfter zeroAssigned)
open Reference

private structure Valid (r : Rule) (f : Facts) (s : Slots) : Prop where
  cap : f.cap = true → Range.word s r.limit ≤ Range.extent s r.view
  room : f.room = true → Range.word s r.index + Range.word s r.room ≤ Range.word s r.limit
  distance : f.distance.holds (Range.word s r.index) (Range.word s r.limit)

private theorem join_right (h : Valid r b s) : Valid r (join a b) s :=
  ⟨fun v => h.cap (Bool.and_eq_true_iff.mp v).2, fun v => h.room (Bool.and_eq_true_iff.mp v).2,
   Analysis.Distance.join_right h.distance⟩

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
    obtain ⟨inner,old⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨pair,left⟩ := Bool.and_eq_true_iff.mp inner
    obtain ⟨x,n⟩ := Bool.and_eq_true_iff.mp pair
    rw [index x,margin left,limit n]
    exact h.room old
  · let kept := if i.sameIndex && i.sameLimit then f.distance else Analysis.Distance.unknown
    have stable : kept.holds (Range.word t r.index) (Range.word t r.limit) := by
      dsimp only [kept]; split
      · rename_i same
        obtain ⟨x,n⟩ := Bool.and_eq_true_iff.mp same
        simpa [index x,limit n] using h.distance
      · exact Or.inl rfl
    exact stable

private theorem word_after {s : Slots} (w : UInt64) (different : d ≠ i) :
    Range.word (s.set! d (some (.word w))) i = Range.word s i :=
  Range.word_eq (Range.set_other d _ i (by simpa using Ne.symm different))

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

private theorem inherit_sound {rel : IR.WordRelation} (h : Bounded view bounds s) (keep : Bounded view kept s)
    (edge : rel.holds (Range.word s a) (Range.word s b)) :
    Bounded view (Remaining.inherit bounds kept rel a b) s := by
  unfold Remaining.inherit; split
  · rename_i hit
    obtain ⟨ordered,member⟩ := Bool.and_eq_true_iff.mp hit
    exact bounded_insert keep (Nat.le_trans (IR.WordRelation.le_of_edge edge ordered) (h b (List.contains_iff_mem.mp member)))
  · exact keep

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
    cases a <;> cases b <;> try exact keep
    rename_i a b
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values raw
    rw [same] at keep ⊢
    have edge : (fn.edge out.ok).holds (Range.word s a) (Range.word s b) := by
      rw [Range.seen rx,Range.seen ry,result]
      exact fn.edge_sound x y
    exact inherit_sound h (inherit_sound h keep edge) (IR.WordRelation.flip_sound edge)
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
  refine ⟨?_,h.remaining.room,?_⟩
  · intro hit
    rcases Bool.or_eq_true_iff.mp hit with old | fresh
    · exact h.remaining.cap old
    · exact h.bounded _ (List.contains_iff_mem.mp fresh)
  · change (if f.cursorZero then f.remaining.distance.strengthen 0 else f.remaining.distance).holds _ _
    split
    · apply Analysis.Distance.strengthen_sound h.remaining.distance
      rw [h.cursorZero (by assumption)]
      simp
    · exact h.remaining.distance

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
  have observe {k : Nat} (same : out.slots = s) (bound : k ≤ Range.word s r.room) :
      Valid r (base.observe f k) out.slots := by
    unfold Facts.observe; split
    · refine ⟨keep.cap,keep.room,Analysis.Distance.strengthen_sound keep.distance ?_⟩
      rw [same]
      have room := h.room (by assumption)
      omega
    · exact keep
  cases which with
  | keep => exact keep
  | zero =>
    refine ⟨keep.cap,keep.room,Analysis.Distance.strengthen_sound keep.distance ?_⟩
    obtain ⟨v,read,done⟩ := bind_ok ran
    change Except.ok 0 = _ at read
    cases read; cases done
    simpa using Nat.le_trans (Range.set_word_le (s := s) r.index 0) (Nat.zero_le (Range.word _ r.limit))
  | difference =>
    refine ⟨keep.cap,fun checked => ?_,keep.distance⟩
    obtain ⟨n,rn,more⟩ := bind_ok ran
    obtain ⟨i,ri,done⟩ := bind_ok more
    cases done
    have ordered := Analysis.Distance.admits_sound h.distance checked
    simp only [Nat.add_zero] at ordered
    have wi := Range.seen ri; have wn := Range.seen rn
    rw [wi,wn] at ordered
    have dv := Range.set_word_le (s := s) r.room ((.sub : Bin).eval n i)
    change _ ≤ (n-i).toNat at dv
    rw [UInt64.toNat_sub_of_le n i (UInt64.le_iff_toNat_le.mpr ordered)] at dv
    rw [word_after _ roomIndex,word_after _ roomLimit,wi,wn]
    change i.toNat + Range.word (s.set! r.room (some (.word ((.sub : Bin).eval n i)))) r.room ≤ n.toNat
    omega
  | bump k _ =>
    refine ⟨keep.cap,keep.room,?_⟩
    obtain ⟨i,ri,more⟩ := bind_ok ran
    obtain ⟨added,rk,done⟩ := bind_ok more
    change Except.ok k = _ at rk
    cases rk; cases done
    rw [word_after _ ineq]
    apply Analysis.Distance.consume_sound h.distance
    rw [Range.seen ri]
    exact Nat.le_trans (Range.set_word_le (s := s) r.index ((.add : Bin).eval i k)) (Nat.mod_le ..)
  | literalLeft cmp k ok =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    change Except.ok k = _ at rx; cases rx
    apply observe same
    rw [Range.seen ry,← taken, result]
    exact IR.WordRelation.lower_sound (IR.WordRelation.flip_sound (cmp.edge_sound k y))
  | literalRight cmp k ok =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    change Except.ok k = _ at ry; cases ry
    apply observe same
    rw [Range.seen rx,← taken, result]
    exact IR.WordRelation.lower_sound (cmp.edge_sound x k)
  | cursorLeft cmp ok =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    refine ⟨keep.cap,keep.room,Analysis.Distance.assume_sound keep.distance ?_⟩
    rw [same,Range.seen rx,Range.seen ry,← taken,result]
    exact cmp.edge_sound x y
  | cursorRight cmp ok =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    refine ⟨keep.cap,keep.room,Analysis.Distance.assume_sound keep.distance ?_⟩
    rw [same,Range.seen rx,Range.seen ry,← taken,result]
    exact IR.WordRelation.flip_sound (cmp.edge_sound x y)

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

private theorem Certificate.extent (c : Certificate p) (trace : History prog policy p start pc s)
    (admit : c.admits pc view i width = true) : Range.word s i + width ≤ Range.extent s view := by
  have init : Observed c.rule {} start := ⟨by constructor <;> simp [Analysis.Distance.holds,Analysis.Distance.unknown],by simp [Bounded],by simp⟩
  obtain ⟨facts,found,h⟩ := Analysis.facts_on_visit ((c.rule.solve_eq p).symm.trans c.closed) init
    (fun eq v => beq_iff_eq.mp eq ▸ intersect_right v) (fun v e => edge_valid c v e) (Range.history_visit trace)
  change (c.table[pc]?).join = some facts at found
  have h := refresh_sound h
  simp only [Certificate.admits,found,Option.any_some,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq] at admit
  obtain ⟨⟨rfl,rfl⟩,cap,fit⟩ := admit
  exact Nat.le_trans (Analysis.Distance.admits_sound h.distance fit) (h.cap cap)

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

end Vive.Core.Remaining
