-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.StreamProof
import Vive.Core.Optimize.Elision.SpanGuard
import Vive.Core.Optimize.Loops.Ordered.Plan

namespace Vive.Core.Loops.Ordered
open Optimizer Optimizer.Elision Reference

def Window.passes (w : Window) (limit size : Nat) :=
  w.fixed ≤ size ∧ (w.rate = 0 ∨ limit ≤ (size - w.fixed) / w.rate)

private theorem Window.limit {w : Window} (gate : w.passes n size) : w.fixed + w.rate*n ≤ size := by
  rcases gate with ⟨first,zero|rate⟩
  · simp [zero,first]
  · by_cases z : w.rate = 0
    · simp [z,first]
    · have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mp rate
      rw [Nat.mul_comm] at this
      omega

/-- The same external-entry guard covers every lap, including a prefix that
    exits early. Word arithmetic can wrap only outside this fitted range. -/
theorem Window.covers (w : Window) {start slope step width limit lap extent : Nat} (inside : lap < limit)
    (fixed : start + width - step ≤ w.fixed) (rate : slope + step ≤ w.rate)
    (fits : w.fixed ≤ extent ∧ (w.rate = 0 ∨ limit ≤ (extent-w.fixed)/w.rate)) :
    start + slope*limit + step*lap + width ≤ extent := by
  have upper := w.limit fits
  have next := Nat.mul_le_mul_left step (show lap + 1 ≤ limit by omega)
  have slopes := Nat.mul_le_mul_right limit rate
  simp only [Nat.add_mul] at slopes
  simp only [Nat.mul_add,Nat.mul_one] at next
  omega

/-- A span based on the counter visits the absolute sample at the
    header, so its first expression needs just the field offset. -/
theorem Window.covers_counter (w : Window) {first lap step offset width limit extent : Nat}
    (inside : first + lap < limit) (fixed : offset + width - step ≤ w.fixed) (rate : step ≤ w.rate)
    (fits : w.fixed ≤ extent ∧ (w.rate = 0 ∨ limit ≤ (extent-w.fixed)/w.rate)) :
    step * first + offset + step * lap + width ≤ extent := by
  have h := w.covers (start := offset) (slope := 0) (width := width) (step := step) inside fixed (by simpa using rate) fits
  simp only [Nat.mul_add,Nat.zero_mul,Nat.add_zero] at h
  omega

/-- Clipping the limit never moves the origin of a counter cell. -/
theorem counterCell_bound (s : Span) {counter first lap stop extent : Nat}
    (cell : counterCell counter s) (active : lap < stop - first)
    (fits : stop ≤ extent / s.width) :
    0 ≤ s.index first lap ∧ s.index first lap + s.width ≤ (extent : Int) := by
  obtain ⟨_,_,scale,step,offset⟩ := of_decide_eq_true cell
  have bound := Window.covers_counter ⟨s.view,0,s.width⟩ (first := first)
    (lap := lap) (step := s.width) (width := s.width) (offset := 0) (limit := stop)
    (extent := extent) (by omega) (by simp) (by simp) ⟨by simp, Or.inr fits⟩
  simp only [Span.index,step,scale,offset,← Int.natCast_mul]
  omega

theorem Window.fitted (w : Window) (verified : w.protects p r t span)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg t.counter) = .ok x) (stop : readArg init t.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (gate : w.passes z.toNat (Incoming.length init w.view))
    (counted : t.count? x.toNat z.toNat = some count) (inside : j < count) :
    0 ≤ span.index b.toNat j ∧ span.index b.toNat j + span.width ≤ (Incoming.length init span.view : Int) := by
  obtain ⟨eligible,entry⟩ := verified
  obtain ⟨⟨post,phase,step_,rel⟩,view,scale,rate,offset⟩ := of_decide_eq_true eligible
  have slack := entry.holds shape start (w.margin t span) (by simp)
  simp only [margin,Form.eval_plus,Form.eval_term,Form.eval_literal,values,operand base,operand stop,
    Range.seen control,Int.neg_mul,Int.sub_mul] at slack
  rw [t.unit_count post phase step_ rel x.toNat_lt z.toNat_lt] at counted
  have n := Option.some.inj counted
  have visit : (↑x.toNat : Int) + ↑j + 1 ≤ ↑z.toNat := by omega
  have end_ := Int.mul_le_mul_of_nonneg_left visit rate
  simp only [Int.mul_add,Int.mul_one] at end_
  have lower := Int.mul_nonneg scale (Int.ofNat_nonneg b.toNat)
  have grow := Int.mul_nonneg rate (Int.ofNat_nonneg j)
  have total := Int.ofNat_le.mpr (Window.limit gate)
  simp only [Int.natCast_add,Int.natCast_mul,view] at total
  unfold Span.index
  omega

/-- The same count and endpoints used by the renderer. A merged window
    tests a quotient, while separate spans test the actual first and last
    element. The original index may wrap outside the accepted interval. -/
def Preflight.passes (fit : Preflight) (init : Slots) (limit count : Nat) :=
  (∀ w ∈ fit.windows.toList, w.passes limit (Incoming.length init w.view)) ∧
  (∀ s ∈ fit.separate.toList, ∀ b, readArg init s.base = .ok b →
    Incoming.length init s.view < UInt64.size ∧ s.divided b.toNat count (Incoming.length init s.view))

theorem Approved.endpoint (c : Approved p r) (member : span ∈ c.spans.toList)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (visited : j < count) :
    0 ≤ span.index b.toNat j ∧ span.index b.toNat j + span.width ≤ (Incoming.length init span.view : Int) := by
  rcases c.coverage _ member with own | ⟨w,used,verified⟩
  · obtain ⟨size,tests⟩ := gate.2 _ own _ base
    have params := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c.literals).2 _ member
    have offset := of_decide_eq_true (Bool.and_eq_true_iff.mp params).2
    exact span.covers (span.division_guard offset size tests) visited
  · exact w.fitted verified shape start control stop base (gate.1 _ used) counted visited

/-- At each admitted lap the fitted translation bounds both summands and
    their product by any factor up to the address unit. The operand bounds
    concern the sum on this lap, before it is scaled to an address. -/
theorem Approved.translated (c : Approved p r) (member : span ∈ c.spans.toList)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (visited : j < count) (size : Incoming.length init span.view < UInt64.size)
    {scale step unit : Nat} (positive : 0 < unit)
    (origin : span.scale = ↑(scale * unit)) (rate : span.step = ↑(step * unit)) (offset : span.offset = 0)
    {lhs rhs k : UInt64} (left : lhs.toNat ≤ scale * b.toNat) (right : rhs.toNat ≤ step * j)
    (factor : k.toNat ≤ unit) :
    ((lhs + rhs).toNat = lhs.toNat + rhs.toNat ∧ (lhs + rhs).toNat ≤ Arithmetic.wordMax / unit) ∧
      IR.Cmp.le.eval lhs (lhs + rhs) ∧ IR.Cmp.le.eval rhs (lhs + rhs) ∧
      IR.Bin.mulHi.eval (lhs + rhs) k = 0 ∧ IR.Bin.mulHi.eval k (lhs + rhs) = 0 := by
  have room := (c.endpoint member shape start control stop base counted gate visited).2
  have index : span.index b.toNat j = ↑((scale * b.toNat + step * j) * unit) := by
    simp only [Span.index,origin,rate,offset,Int.add_zero,Int.natCast_mul,Int.natCast_add,Int.add_mul]
    ac_rfl
  rw [index] at room
  unfold UInt64.size at size
  have total := Nat.mul_le_mul_right unit (Nat.add_le_add left right)
  have lower := Nat.mul_le_mul_left (lhs.toNat + rhs.toNat) (show 1 ≤ unit from positive)
  have upper := Nat.mul_le_mul_left (lhs.toNat + rhs.toNat) factor
  have small : lhs.toNat + rhs.toNat < 2^64 := by omega
  have exact_ : (lhs + rhs).toNat = lhs.toNat + rhs.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt small]
  have fits : (lhs + rhs).toNat * k.toNat < 2^64 := by rw [exact_]; omega
  refine ⟨⟨exact_,?_⟩,?_⟩
  · rw [exact_,Nat.le_div_iff_mul_le positive]
    unfold Arithmetic.wordMax UInt64.size
    omega
  simp [IR.Cmp.eval,UInt64.le_iff_toNat_le,IR.Bin.eval,exact_,Nat.mul_comm k.toNat,
    Nat.div_eq_of_lt (exact_ ▸ fits)]

private theorem productOperand (q : Stream.Fitted) (hit : q.input? a b = some arg)
    (left : readArg s a = .ok l) (right : readArg s b = .ok v) :
    ∃ x k, readArg s arg = .ok x ∧ k.toNat ≤ q.unit ∧
      ((l = x ∧ v = k) ∨ (l = k ∧ v = x)) := by
  cases a <;> cases b <;> simp only [Stream.Fitted.input?] at hit <;> try contradiction
  all_goals split at hit <;> try contradiction
  all_goals cases hit
  · cases left
    exact ⟨_,_,right,by assumption,.inr ⟨rfl,rfl⟩⟩
  · cases right
    exact ⟨_,_,left,by assumption,.inl ⟨rfl,rfl⟩⟩

theorem fitted_decisions (a : Arithmetic.Plan) (pc : Nat) :
    (a.highZero pc → a.facts.contains pc) ∧ (a.taken pc → a.tests.contains pc ∨ a.facts.contains pc) := by
  by_cases hit : pc ∈ a.facts
  · simp [Std.HashMap.mem_iff_contains.mp hit]
  · have miss := Std.HashMap.getElem?_eq_none hit
    simp [Arithmetic.Plan.highZero,Arithmetic.Plan.taken,miss]
    exact Or.inl

private theorem readUnscaled (base : readArg init b = .ok i) (read : readArg s arg = .ok x)
    (verified : (Stream.unscaled arg b scale step).holds (values s) (values init) j) :
    x = (scale*i.toNat).toUInt64 + (step*j).toUInt64 := by
  have eq := Stream.equation_holds.mp verified
  simp only [Form.eval_plus,Form.eval_literal,operand read,operand base,Int.zero_add] at eq
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat']
  have := x.toNat_lt
  omega

/-- The arithmetic decision refers to the instruction at this visit.
    The rest of the procedure can still observe its original outputs. -/
def FittedResult (s : Slots) : Op → Prop
  | .bin .mulHi _ a b => ∀ x y, readArg s a = .ok x → readArg s b = .ok y → IR.Bin.mulHi.eval x y = 0
  | .cmp .le a b => ∀ x y, readArg s a = .ok x → readArg s b = .ok y → IR.Cmp.le.eval x y
  | _ => False

theorem Approved.fitted_arithmetic (c : Approved p r) (selected : c.arithmetic.facts.contains pc)
    (site : p.code[pc]? = some (.step op ok err))
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (passed : Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok w) (stop : readArg init c.trip.limit = .ok z)
    (valid : ∀ span ∈ c.spans, Incoming.length init span.view < UInt64.size ∧ ∃ i, readArg init span.base = .ok i)
    (counted : c.trip.count? w.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Stream.Path (Stream.frame c.requires) p policy (members r) r.header init j pc s) :
    FittedResult s op := by
  have found := Std.HashMap.mem_iff_contains.mpr selected
  let q := c.arithmetic.facts[pc]
  have used : (pc,q) ∈ c.arithmetic.facts.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr Std.HashMap.getElem?_eq_some_getElem
  obtain ⟨_,ready,⟨sched⟩⟩ := c.projection.active (.inr (List.ne_nil_of_mem used)) shape start passed control
  obtain ⟨away,es,issued,record⟩ := sched.factors _ used
  have visited := sched.visits shape ready control stop counted path away
  simp only [Array.toArray_toList,Stream.Fitted.at?,site] at issued
  cases hit : c.spans[q.field]? with
  | none => simp [hit] at issued
  | some span =>
    simp only [hit,bind,Option.bind] at issued
    split at issued <;> try contradiction
    rename_i supported
    let scale := span.scale.toNat / q.unit
    let step := span.step.toNat / q.unit
    have member := Array.mem_of_getElem? hit
    obtain ⟨size,i,base⟩ := valid span member
    let lhs := (scale*i.toNat).toUInt64
    let rhs := (step*j).toUInt64
    have both (k : UInt64) (bound : k.toNat ≤ q.unit) :=
      c.translated (Array.mem_toList_iff.mpr member) shape start control stop base counted gate
        visited size supported.1 supported.2.1 supported.2.2.1 supported.2.2.2 (lhs:=lhs) (rhs:=rhs)
        (by simp [lhs,scale,Nat.mod_le]) (by simp [rhs,step,Nat.mod_le]) bound
    have read {arg x a b} (value : readArg s arg = .ok x)
        (eq : Stream.unscaled arg span.base a b ∈ sched.trace.rows.at pc) :=
      readUnscaled base value ((sched.trace.facts shape ready path).2 _ eq)
    unfold Stream.Fitted.terms? at issued
    split at issued <;> try contradiction
    · rename_i d a b kind
      intro l v left right
      cases input : q.input? a b with
      | none => simp [input] at issued
      | some arg =>
        simp [input] at issued
        subst es
        simp at record
        obtain ⟨x,k,value,bound,order⟩ := productOperand q input left right
        have sum : x = lhs + rhs := read value record
        have high := (both k bound).2.2.2
        rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [sum]; exact high.1
        · rw [sum]; exact high.2
    · intro l v left right
      cases issued
      simp at record
      have lo : l = lhs := by simpa [lhs,scale] using read left record.1
      have sum : v = lhs + rhs := read right record.2
      rw [lo,sum]
      exact (both 0 (by simp)).2.1
    · intro l v left right
      cases issued
      simp at record
      have lo : l = rhs := by simpa [rhs,step] using read left record.1
      have sum : v = lhs + rhs := read right record.2
      rw [lo,sum]
      exact (both 0 (by simp)).2.2.1
    · split at issued <;> try contradiction
      intro l v left right
      cases issued
      simp at record
      have sum : l = lhs + rhs := read left record
      cases right
      simp only [sum,IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le]
      exact Nat.le_trans (both 0 (by simp)).1.2 (by assumption)

theorem Approved.access (c : Approved p r) (member : span ∈ c.spans.toList)
    (code : Access.streamAt p span.pc = some a)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (passed : Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Stream.Path (Stream.frame c.requires) p policy (members r) r.header init j span.pc s) (index : readArg s a.index = .ok v) :
    j < count ∧ (v.toNat : Int) = span.index b.toNat j % 2^64 ∧ v.toNat + a.width ≤ extent s a.owner := by
  obtain ⟨width,visited,equal,addr⟩ := c.projection.address member code shape start passed control stop counted base path index
  have room := c.endpoint member shape start control stop base counted gate visited
  have actual := length_le init span.view
  refine ⟨visited,addr,?_⟩
  omega


/-- Without a separate span the renderer may omit the trip-count
    computation. The merged guard already requires a strict unit trip. -/
theorem Approved.distance (c : Approved p r) (member : s ∈ c.spans.toList)
    (merged : c.fit.separate.isEmpty) (x y : UInt64) :
    c.trip.count? x.toNat y.toNat = some (y.toNat - x.toNat) := by
  rcases c.coverage _ member with own | ⟨w,_,verified⟩
  · simp [Array.isEmpty] at merged
    simp [merged] at own
  · obtain ⟨⟨post,phase,step_,rel⟩,_⟩ := of_decide_eq_true verified.1
    exact c.trip.unit_count post phase step_ rel x.toNat_lt y.toNat_lt

/-- The count may omit a last lap with a live scalar result. For a
    descending span the C pointer starts at the low end of that prefix. -/
def low (s : Span) (base count : Nat) := s.index base (if s.step < 0 then count-1 else 0)

private theorem chunk (s : Span) (unit : s.step.natAbs = width) (element : s.width = width)
    (a : 0 ≤ s.index base 0 ∧ s.index base 0 + s.width ≤ (size : Int))
    (b : 0 ≤ s.index base n ∧ s.index base n + s.width ≤ (size : Int)) :
    0 ≤ low s base (n+1) ∧ low s base (n+1) + ((n+1)*width : Nat) ≤ size := by
  by_cases down : s.step < 0
  · have move : s.step = -(width : Int) := by omega
    simp only [low,if_pos down,Nat.add_sub_cancel]
    simp only [Span.index,move,element,Int.neg_mul,Int.natCast_zero,Int.mul_zero,Nat.add_mul,Nat.one_mul,
      Int.natCast_add,Int.natCast_mul,Int.mul_comm (n:Int)] at *
    omega
  · have move : s.step = width := by omega
    simp only [low,if_neg down]
    simp only [Span.index,move,element,Int.natCast_zero,Int.mul_zero,Nat.add_mul,Nat.one_mul,
      Int.natCast_add,Int.natCast_mul,Int.mul_comm (n:Int)] at *
    omega

theorem Approved.bulk_bound (c : Approved p r) (chosen : c.bulk = some copy)
    (selected : copy.transfer = .copy span ∨ copy.destination = .view span)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (positive : 0 < copied) (within : copied ≤ count) :
    0 ≤ low span b.toNat copied ∧
      low span b.toNat copied + (copied * copy.destination.width : Nat) ≤ Incoming.length init span.view := by
  have checked := c.contiguous
  simp only [chosen,Option.all_some,Bulk.coveredBy,Bool.and_eq_true] at checked
  have covered : (span ∈ c.spans.toList ∧ span.step.natAbs = copy.destination.width) ∧
      span.width = copy.destination.width := by
    rcases selected with src | dst
    · simpa [src] using checked.2
    · simpa [dst] using checked.1
  cases copied with
  | zero => omega
  | succ n =>
    apply chunk span covered.1.2 covered.2
    all_goals exact c.endpoint covered.1.1 shape start control stop base counted gate (by omega)

end Vive.Core.Loops.Ordered
