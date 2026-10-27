import Vive.Values.RangeReference
import Vive.Values.ReferenceHistory

/-! Prove byte extents from checked word subtraction and a bounded cursor.
    Facts intersect at joins, including ordinary refusals and loop backedges. -/
namespace Vive.Values.Remaining

structure Rule where
  view : Nat
  index : Nat
  limit : Nat
  room : Nat
  width : Nat
  deriving DecidableEq, Inhabited

structure Facts where
  cap : Bool := false
  ordered : Bool := false
  room : Bool := false
  wide : Bool := false
  one : Bool := false
  deriving DecidableEq, Inhabited

private def join (x y : Facts) : Facts :=
  ⟨x.cap && y.cap, x.ordered && y.ordered, x.room && y.room, x.wide && y.wide, x.one && y.one⟩

private def Rule.cursor (r : Rule) : Range.Rule := ⟨r.view,r.index,r.limit⟩
private def Rule.margin (r : Rule) : Range.Rule := ⟨r.view,r.room,r.limit⟩

private def preserve (f : Facts) (i rem : Range.Effect) : Facts :=
  let stable := i.sameIndex && i.sameLimit
  ⟨i.measured || (i.sameLength && i.sameLimit && f.cap), stable && f.ordered,
   stable && rem.sameIndex && f.room, stable && f.wide, i.compared || (stable && f.one)⟩

private inductive Action (r : Rule) : Op → Bool → Type where
  | zero (ok) : Action r (.set r.index (.lit 0)) ok
  | difference (ok) : Action r (.bin .sub r.room (.reg r.limit) (.reg r.index)) ok
  | bump (k ok) : Action r (.bin .add r.index (.reg r.index) (.lit k)) ok
  | atLeast (k) (width : k.toNat = r.width) : Action r (.cmp .le (.lit k) (.reg r.room)) true
  | notBelow (k) (width : k.toNat = r.width) : Action r (.cmp .lt (.reg r.room) (.lit k)) false
  | unequal : Action r (.cmp .eq (.reg r.index) (.reg r.limit)) false
  | ordered : Action r (.cmp .le (.reg r.index) (.reg r.limit)) true
  | keep {op ok} : Action r op ok

private def Rule.action (r : Rule) : (op : Op) → (ok : Bool) → Action r op ok
  | .set d (.lit 0), ok => if h : d = r.index then h ▸ Action.zero ok else .keep
  | .bin .sub d (.reg n) (.reg i), ok =>
    if h : d = r.room ∧ n = r.limit ∧ i = r.index then by rcases h with ⟨rfl,rfl,rfl⟩; exact .difference ok else .keep
  | .bin .add d (.reg i) (.lit k), ok =>
    if h : d = r.index ∧ i = r.index then by rcases h with ⟨rfl,hs⟩; subst i; exact .bump k ok else .keep
  | .cmp .le (.lit k) (.reg rem), true =>
    if h : k.toNat = r.width ∧ rem = r.room then by rcases h with ⟨hw,rfl⟩; exact .atLeast k hw else .keep
  | .cmp .lt (.reg rem) (.lit k), false =>
    if h : k.toNat = r.width ∧ rem = r.room then by rcases h with ⟨hw,rfl⟩; exact .notBelow k hw else .keep
  | .cmp .eq (.reg i) (.reg n), false =>
    if h : i = r.index ∧ n = r.limit then by rcases h with ⟨rfl,rfl⟩; exact .unequal else .keep
  | .cmp .le (.reg i) (.reg n), true =>
    if h : i = r.index ∧ n = r.limit then by rcases h with ⟨rfl,rfl⟩; exact .ordered else .keep
  | _, _ => .keep

private def Action.apply (r : Rule) (base f : Facts) {op ok} : Action r op ok → Facts
  | .zero _ | .ordered => {base with ordered := true}
  | .difference _ => {base with room := f.ordered}
  | .bump k _ => {base with ordered := (k.toNat == r.width && f.wide) || (k == 1 && f.one)}
  | .atLeast .. | .notBelow .. => {base with wide := base.wide || f.room}
  | .unequal => {base with one := base.one || f.ordered}
  | .keep => base

private def Rule.transfer (r : Rule) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  (r.action op ok).apply r (preserve f (r.cursor.effect ok op) (r.margin.effect ok op)) f

/-- Scalar upper bounds relative to this rule's view. Copies and unsigned
    comparison edges can carry a measured extent to a different loop limit. -/
private def keptBounds (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  match Range.writtenSlots ok op with
  | some changed => if view ∈ changed then [] else bounds.filter (!changed.contains ·)
  | none => []

private def boundedAfter (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  let kept := keptBounds view bounds ok op
  match op with
  | .len d src => if src == view && d != view then kept.insert d else kept
  | .set d (.reg src) => if d != view && bounds.contains src then kept.insert d else kept
  | .cmp .lt (.reg a) (.reg b) =>
    if ok then (if bounds.contains b then kept.insert a else kept)
    else (if bounds.contains a then kept.insert b else kept)
  | _ => kept

private def zeroAssigned (index : Nat) : Op → Bool
  | .set d (.lit w) => d == index && w == 0
  | _ => false

private def Rule.zeroAfter (r : Rule) (zero ok : Bool) (op : Op) :=
  zeroAssigned r.index op || (r.cursor.effect ok op).sameIndex && zero

structure Observations where
  remaining : Facts := {}
  bounded : List Nat := []
  cursorZero : Bool := false
  deriving DecidableEq, Inhabited

private def intersect (x y : Observations) : Observations :=
  ⟨join x.remaining y.remaining, x.bounded.filter y.bounded.contains, x.cursorZero && y.cursorZero⟩

private def Rule.refresh (r : Rule) (f : Observations) : Facts :=
  { f.remaining with cap := f.remaining.cap || f.bounded.contains r.limit,
                     ordered := f.remaining.ordered || f.cursorZero }

private def Rule.normalize (r : Rule) (f : Observations) : Observations :=
  { f with remaining := r.refresh f }

private def Rule.advance (r : Rule) (op : Op) (ok : Bool) (f : Observations) : Observations :=
  r.normalize ⟨r.transfer op ok (r.refresh f), boundedAfter r.view f.bounded ok op,r.zeroAfter f.cursorZero ok op⟩

private def Rule.edges (r : Rule) (p : CheckedProc) (pc : Nat) (f : Observations) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,r.advance op true f),(no,r.advance op false f)]
  | _ => []

structure Certificate (proc : CheckedProc) where
  rule : Rule
  distinct : [rule.view,rule.index,rule.limit,rule.room].Nodup
  table : Array (Option Observations)
  closed : Optimize.forward proc.code.size {} intersect (rule.edges proc) = some table

private def Certificate.admits (c : Certificate proc) (pc view index width : Nat) :=
  view == c.rule.view && index == c.rule.index && (c.table[pc]?).join.any fun observations =>
    let f := c.rule.refresh observations
    f.cap && ((width == c.rule.width && f.wide) || (width == 1 && f.one))

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (p : Plan proc) (pc view : Nat) (idx : Arg) (width : Nat) :=
  match idx with
  | .reg i => p.any fun c => c.admits pc view i width
  | _ => false

private def access : Instr → Option (Nat × Nat × Nat)
  | .step (.byteLoad _ view (.reg i) layout) .. | .step (.byteStore view (.reg i) _ layout) .. =>
    some (view,i,layout.bytes)
  | _ => none

/-- Discovery ignores control flow and invalidation. Every supported way to
    inherit a measured bound adds an edge; only the certificate can admit use. -/
private def reachableLimits (links : Std.HashMap Nat (List Nat)) (seeds : List Nat)
    (slots : Nat) : Std.HashSet Nat := Id.run do
  let mut reached : Std.HashSet Nat := {}
  let mut pending := []
  for seed in seeds do
    unless reached.contains seed do
      reached := reached.insert seed
      pending := seed :: pending
  -- Checked registers are slots, and each enters the worklist only once.
  for _ in [:slots] do
    let next :: rest := pending | break
    pending := rest
    for dest in links.getD next [] do
      unless reached.contains dest do
        reached := reached.insert dest
        pending := dest :: pending
  return reached

def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut uses := #[]
  let mut subs : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut measured : Std.HashMap Nat (List Nat) := {}
  let mut links : Std.HashMap Nat (List Nat) := {}
  let mut tests : Std.HashSet (Nat × Nat) := {}
  for pc in [:p.code.size] do
    let ins := p.code[pc]!
    if let some (view,i,w) := access ins then uses := uses.push (pc,view,i,w)
    match ins with
    | .step (.bin .sub rem (.reg n) (.reg i)) .. =>
      subs := subs.insert i ((rem,n) :: subs.getD i [])
    | .step (.len n view) .. => measured := measured.alter view fun prev => n :: prev.getD []
    | .step (.set dst (.reg src)) .. => links := links.alter src fun prev => dst :: prev.getD []
    | .step (.cmp .lt (.reg a) (.reg b)) .. =>
      links := links.alter a fun prev => b :: prev.getD []
      links := links.alter b fun prev => a :: prev.getD []
    | .step (.cmp .le (.lit k) (.reg rem)) .. | .step (.cmp .lt (.reg rem) (.lit k)) .. =>
      tests := tests.insert (rem,k.toNat)
    | _ => pure ()
  if uses.isEmpty || subs.isEmpty || tests.isEmpty then return []
  let mut limits : Std.HashMap Nat (Std.HashSet Nat) := {}
  for (_,view,_,width) in uses do
    if width > 1 && !limits.contains view then
      limits := limits.insert view (reachableLimits links (measured.getD view []) p.decl.slots.length)
  let mut rules : List Rule := []
  for (_,view,i,width) in uses do
    if width > 1 then
      for (rem,n) in subs.getD i [] do
        if (limits[view]?).any (·.contains n) && tests.contains (rem,width) then
          rules := rules.insert ⟨view,i,n,rem,width⟩
  return rules.filterMap fun r => do
    if h : [r.view,r.index,r.limit,r.room].Nodup then
      match closed : Optimize.forward p.code.size {} intersect (r.edges p) with
      | some table =>
        let c : Certificate p := ⟨r,h,table,closed⟩
        guard <| uses.any fun (pc,v,i,w) => c.admits pc v i w
        return c
      | none => none
    else none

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
