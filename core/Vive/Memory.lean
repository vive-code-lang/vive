import Std

/-!
Structured forks of borrowed views into a fixed, live heap. Addresses name cells by
allocation and offset. An array of extents bounds the otherwise untyped raw
machine. Each child borrows a view for its scope. The parent resumes after the join.
-/
namespace Vive.Memory

abbrev Address := Nat × Nat
abbrev Layout := Array Nat

structure Span where
  alloc : Nat
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

namespace Span

def addr (s : Span) (i : Nat) : Address := (s.alloc, s.start + i)

/-- Offsets and lengths count cells in a common address unit. -/
def disjoint (a b : Span) : Prop :=
  a.alloc ≠ b.alloc ∨ a.len = 0 ∨ b.len = 0 ∨
  a.start + a.len ≤ b.start ∨ b.start + b.len ≤ a.start

instance (a b : Span) : Decidable (a.disjoint b) := by unfold disjoint; infer_instance

theorem disjoint_addr_ne {a b : Span} (hd : a.disjoint b) {i j : Nat}
    (hi : i < a.len) (hj : j < b.len) : a.addr i ≠ b.addr j := by
  intro heq
  have ha : a.alloc = b.alloc := congrArg Prod.fst heq
  have ho : a.start + i = b.start + j := congrArg Prod.snd heq
  unfold disjoint at hd
  omega

/-- The interval test is exact, including empty views strictly inside another view. -/
theorem disjoint_iff {a b : Span} : a.disjoint b ↔
    ∀ i j, i < a.len → j < b.len → a.addr i ≠ b.addr j := by
  constructor
  · exact fun hd _ _ hi hj => disjoint_addr_ne hd hi hj
  · intro apart
    by_cases hd : a.disjoint b
    · exact hd
    exfalso
    unfold disjoint at hd
    have ha : a.alloc = b.alloc := by omega
    by_cases h : a.start ≤ b.start
    · apply apart (b.start - a.start) 0 (by omega) (by omega)
      simp [addr, ha] <;> omega
    · apply apart 0 (a.start - b.start) (by omega) (by omega)
      simp [addr, ha] <;> omega

def within (child parent : Span) : Prop :=
  child.alloc = parent.alloc ∧ parent.start ≤ child.start ∧
    child.start + child.len ≤ parent.start + parent.len

instance (child parent : Span) : Decidable (child.within parent) := by
  unfold within; infer_instance

theorem addr_within {child parent : Span} (h : child.within parent) {i : Nat}
    (hi : i < child.len) : ∃ j, j < parent.len ∧ child.addr i = parent.addr j := by
  obtain ⟨ha, hs, he⟩ := h
  refine ⟨child.start - parent.start + i, by omega, ?_⟩
  simp [addr, ha] <;> omega

def fits (s : Span) (sizes : Layout) : Prop :=
  match sizes[s.alloc]? with
  | some cap => s.start + s.len ≤ cap
  | none => False

instance (s : Span) (sizes : Layout) : Decidable (s.fits sizes) := by
  unfold fits; split <;> infer_instance

theorem within_fits {child parent : Span} {sizes : Layout} (h : child.within parent)
    (hp : parent.fits sizes) : child.fits sizes := by
  obtain ⟨ha, _, he⟩ := h
  unfold fits at *
  rw [ha]
  cases hs : sizes[parent.alloc]? <;> simp [hs] at * <;> omega

theorem disjoint_subspans {a b c d : Span} (hd : a.disjoint b)
    (hc : c.within a) (he : d.within b) : c.disjoint d := by
  obtain ⟨hca, hcstart, hcend⟩ := hc
  obtain ⟨hdb, hdstart, hdend⟩ := he
  unfold disjoint at *
  omega

def split? (s : Span) (cut : Nat) : Option (Span × Span) :=
  if cut ≤ s.len then
    some (⟨s.alloc, s.start, cut⟩, ⟨s.alloc, s.start + cut, s.len - cut⟩)
  else none

theorem split?_sound {s left right : Span} {cut : Nat}
    (h : s.split? cut = some (left, right)) :
    left.within s ∧ right.within s ∧ left.disjoint right ∧ left.len + right.len = s.len := by
  unfold split? at h
  split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h
  simp [within, disjoint] <;> omega

theorem split?_disjoint {s left right : Span} {cut : Nat}
    (h : s.split? cut = some (left, right)) : left.disjoint right :=
  (split?_sound h).2.2.1

end Span

/-- Placement for one address space of uniformly sized cells. The allocator supplies
the base of each live allocation. `addressSpace` is the exclusive byte upper bound. -/
structure Placement where
  sizes : Layout
  base : Nat → Nat
  cellBytes : Nat
  addressSpace : Nat

namespace Placement

def block (p : Placement) (i : Fin p.sizes.size) : Span :=
  ⟨0, p.base i, p.sizes[i.val] * p.cellBytes⟩

def valid (p : Placement) : Prop :=
  0 < p.cellBytes ∧
  (∀ i, (p.block i).start + (p.block i).len ≤ p.addressSpace) ∧
  ∀ i j, i ≠ j → (p.block i).disjoint (p.block j)

instance (p : Placement) : Decidable p.valid := by unfold valid; infer_instance

def byte (p : Placement) (a : Address) (k : Nat) : Nat :=
  p.base a.1 + (a.2 * p.cellBytes + k)

private theorem byte_lt_next {i j width k : Nat} (hij : i < j) (hk : k < width) :
    i * width + k < j * width :=
  calc
    i * width + k < i * width + width := Nat.add_lt_add_left hk _
    _ = (i + 1) * width := by simp [Nat.add_mul]
    _ ≤ j * width := Nat.mul_le_mul_right width hij

private theorem block_offset {p : Placement} {s : Span} {i k : Nat} (hf : s.fits p.sizes)
    (hi : i < s.len) (hk : k < p.cellBytes) :
    ∃ h : s.alloc < p.sizes.size,
      (s.start + i) * p.cellBytes + k < (p.block ⟨s.alloc, h⟩).len := by
  by_cases h : s.alloc < p.sizes.size
  · have size : s.start + s.len ≤ p.sizes[s.alloc] := by simpa [Span.fits, h] using hf
    refine ⟨h, ?_⟩
    change (s.start + i) * p.cellBytes + k < p.sizes[s.alloc] * p.cellBytes
    exact byte_lt_next (by omega) hk
  · simp [Span.fits, getElem?_neg p.sizes s.alloc h] at hf

theorem byte_inBounds {p : Placement} (hp : p.valid) {s : Span} {i k : Nat}
    (hf : s.fits p.sizes) (hi : i < s.len) (hk : k < p.cellBytes) :
    p.byte (s.addr i) k < p.addressSpace := by
  obtain ⟨h, hoff⟩ := block_offset hf hi hk
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff _) (hp.2.1 ⟨s.alloc, h⟩)

/-- Distinct symbolic cells stay separate at every intra-cell byte. Allocations
may be adjacent and empty spans may have an end at `addressSpace`. -/
theorem disjoint_bytes {p : Placement} (hp : p.valid) {s t : Span} (sep : s.disjoint t)
    (fs : s.fits p.sizes) (ft : t.fits p.sizes) {i j u v : Nat}
    (hi : i < s.len) (hj : j < t.len) (hu : u < p.cellBytes) (hv : v < p.cellBytes) :
    p.byte (s.addr i) u ≠ p.byte (t.addr j) v := by
  by_cases same : s.alloc = t.alloc
  · have ne := Span.disjoint_addr_ne sep hi hj
    have cells : s.start + i ≠ t.start + j := fun eq => ne (Prod.ext same eq)
    rcases Nat.lt_or_gt_of_ne cells with before | after
    · have bound := byte_lt_next before hu
      simp only [byte, Span.addr, same]
      omega
    · have bound := byte_lt_next after hv
      simp only [byte, Span.addr, same]
      omega
  · obtain ⟨hs, os⟩ := block_offset fs hi hu
    obtain ⟨ht, ot⟩ := block_offset ft hj hv
    have blocks := hp.2.2 ⟨s.alloc, hs⟩ ⟨t.alloc, ht⟩ (fun h => same (congrArg Fin.val h))
    exact fun eq => Span.disjoint_addr_ne blocks os ot (Prod.ext rfl eq)

/-- The result survives truncation to an ABI pointer word when the allocator's
address space fits. Taking `cellBytes = 4` quantifies over all four byte lanes. -/
theorem word_bytes_ne {p : Placement} (hp : p.valid) {bits : Nat} (space : p.addressSpace ≤ 2^bits)
    {s t : Span} (sep : s.disjoint t) (fs : s.fits p.sizes) (ft : t.fits p.sizes)
    {i j u v : Nat} (hi : i < s.len) (hj : j < t.len) (hu : u < p.cellBytes) (hv : v < p.cellBytes) :
    BitVec.ofNat bits (p.byte (s.addr i) u) ≠ BitVec.ofNat bits (p.byte (t.addr j) v) := by
  have bs := Nat.lt_of_lt_of_le (byte_inBounds hp fs hi hu) space
  have bt := Nat.lt_of_lt_of_le (byte_inBounds hp ft hj hv) space
  intro eq
  apply disjoint_bytes hp sep fs ft hi hj hu hv
  simpa [Nat.mod_eq_of_lt bs, Nat.mod_eq_of_lt bt] using congrArg BitVec.toNat eq

end Placement

inductive Mode where
  | read | write
  deriving DecidableEq, Repr

structure Loan where
  span : Span
  mode : Mode
  deriving DecidableEq, Repr

/-- Exclusive access can read or write. Shared access can only read. -/
def Loan.grants (l : Loan) (m : Mode) : Prop := l.mode = .write ∨ m = .read

instance (l : Loan) (m : Mode) : Decidable (l.grants m) := by unfold Loan.grants; infer_instance

def Loan.compatible (a b : Loan) : Prop :=
  a.span.disjoint b.span ∨ (a.mode = .read ∧ b.mode = .read)

instance (a b : Loan) : Decidable (a.compatible b) := by unfold Loan.compatible; infer_instance

/-- Borrowing may narrow the range and downgrade exclusive access to shared access. -/
def Loan.reborrow (child parent : Loan) : Prop :=
  child.span.within parent.span ∧ parent.grants child.mode

instance (child parent : Loan) : Decidable (child.reborrow parent) := by
  unfold Loan.reborrow; infer_instance

theorem Loan.compatible_reborrow {a b c d : Loan} (hab : a.compatible b)
    (hc : c.reborrow a) (hd : d.reborrow b) : c.compatible d := by
  rcases hab with sep | ⟨ha, hb⟩
  · exact Or.inl (Span.disjoint_subspans sep hc.1 hd.1)
  · exact Or.inr ⟨hc.2.resolve_left (by simp [ha]), hd.2.resolve_left (by simp [hb])⟩

inductive Action where
  | load
  | store (value : Nat)
  deriving DecidableEq, Repr

def Action.mode : Action → Mode
  | .load => .read
  | .store _ => .write

structure Instr where
  index : Nat
  action : Action
  deriving DecidableEq, Repr

structure Event where
  addr : Address
  action : Action
  deriving DecidableEq, Repr

def Instr.erase (op : Instr) (l : Loan) : Event := ⟨l.span.addr op.index, op.action⟩

def Loan.allows (l : Loan) (op : Instr) : Prop :=
  op.index < l.span.len ∧ l.grants op.action.mode

instance (l : Loan) (op : Instr) : Decidable (l.allows op) := by unfold Loan.allows; infer_instance

def Event.races (a b : Event) : Prop :=
  a.addr = b.addr ∧ (a.action.mode = .write ∨ b.action.mode = .write)

/-- A footprint on raw addresses. It mentions neither the checker nor an instruction's
source spelling, so it can describe the events of an entire subtree. -/
def Loan.covers (l : Loan) (e : Event) : Prop :=
  ∃ i, i < l.span.len ∧ l.span.addr i = e.addr ∧ l.grants e.action.mode

theorem Loan.reborrow_covers {child parent : Loan} (h : child.reborrow parent)
    {e : Event} (he : child.covers e) : parent.covers e := by
  obtain ⟨i, hi, hiaddr, mode⟩ := he
  obtain ⟨j, hj, same⟩ := Span.addr_within h.1 hi
  refine ⟨j, hj, same.symm.trans hiaddr, ?_⟩
  rcases h.2 with pwrite | cread
  · exact .inl pwrite
  · exact .inr (mode.resolve_left (by simp [cread]))

theorem compatible_noRace {a b : Loan} {e f : Event} (h : a.compatible b)
    (he : a.covers e) (hf : b.covers f) : ¬ e.races f := by
  intro ⟨same, writes⟩
  obtain ⟨i, hi, haddr, mode⟩ := he
  obtain ⟨j, hj, haddr', mode'⟩ := hf
  rcases h with sep | ⟨ha, hb⟩
  · exact Span.disjoint_addr_ne sep hi hj (haddr.trans (same.trans haddr'.symm))
  · have er := mode.resolve_left (by simp [ha])
    have fr := mode'.resolve_left (by simp [hb])
    simp [er, fr] at writes

inductive Program where
  | skip
  | access (op : Instr)
  | seq (first second : Program)
  | fork (a : Loan) (left : Program) (b : Loan) (right : Program)
  deriving Repr

namespace Program

/-- At a fork both loans must come from this parent. Only the child loans are in
scope in their respective branches. A sequential continuation uses the parent again. -/
def check (p : Program) (l : Loan) : Bool :=
  match p with
  | .skip => true
  | .access op => decide (l.allows op)
  | .seq p q => p.check l && q.check l
  | .fork a p b q =>
    decide (a.reborrow l ∧ b.reborrow l ∧ a.compatible b) && p.check a && q.check b

def checkRoot (p : Program) (sizes : Layout) (root : Loan) : Bool :=
  decide (root.span.fits sizes) && p.check root

/-- Every successful dynamic split can supply sibling loans. No further aliasing
condition on the cut is needed. -/
theorem check_split {root : Loan} {a b : Span} {cut : Nat}
    (hs : root.span.split? cut = some (a, b)) (p q : Program) :
    (.fork ⟨a, root.mode⟩ p ⟨b, root.mode⟩ q : Program).check root =
    (p.check ⟨a, root.mode⟩ && q.check ⟨b, root.mode⟩) := by
  obtain ⟨ha, hb, sep, _⟩ := Span.split?_sound hs
  have grants : root.grants root.mode := by cases h : root.mode <;> simp [Loan.grants, h]
  simp [check, Loan.reborrow, Loan.compatible, ha, hb, sep, grants]

/-- All leaf events. This is a footprint enumeration, independent of execution order. -/
def events (p : Program) (l : Loan) : List Event :=
  match p with
  | .skip => []
  | .access op => [op.erase l]
  | .seq p q => p.events l ++ q.events l
  | .fork a p b q => p.events a ++ q.events b

/-- Check actual raw events at every fork, including pairs buried under nested forks.
A sequence orders its two subprograms, so there is no cross-sequence race. -/
def raceFree (p : Program) (l : Loan) : Prop :=
  match p with
  | .skip | .access _ => True
  | .seq p q => p.raceFree l ∧ q.raceFree l
  | .fork a p b q => p.raceFree a ∧ q.raceFree b ∧
    ∀ x ∈ p.events a, ∀ y ∈ q.events b, ¬ x.races y

theorem sound (p : Program) (l : Loan) (accepted : p.check l = true) :
    p.raceFree l ∧ ∀ e ∈ p.events l, l.covers e := by
  induction p generalizing l with
  | skip => simp [events, raceFree]
  | access op =>
    simp [check] at accepted
    exact ⟨True.intro, by
      simpa [events] using (show l.covers (op.erase l) from
        ⟨op.index, accepted.1, rfl, accepted.2⟩)⟩
  | seq p q ih jh =>
    simp [check] at accepted
    obtain ⟨ps, pc⟩ := ih l accepted.1
    obtain ⟨qs, qc⟩ := jh l accepted.2
    refine ⟨⟨ps, qs⟩, ?_⟩
    intro e he
    exact (List.mem_append.mp he).elim (pc _) (qc _)
  | fork a p b q ih jh =>
    simp [check] at accepted
    obtain ⟨⟨⟨ac, bc, sep⟩, hp⟩, hq⟩ := accepted
    obtain ⟨ps, pc⟩ := ih a hp
    obtain ⟨qs, qc⟩ := jh b hq
    refine ⟨⟨ps, qs, fun x hx y hy => compatible_noRace sep (pc x hx) (qc y hy)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with hp | hq
    · exact Loan.reborrow_covers ac (pc e hp)
    · exact Loan.reborrow_covers bc (qc e hq)

end Program

/-- Reads and writes in the raw machine operate on absolute addresses. -/
abbrev Store := Address → Nat

def Event.perform (e : Event) (mem : Store) : Store × Nat :=
  match e.action with
  | .load => (mem, mem e.addr)
  | .store v => (fun a => if a = e.addr then v else mem a, v)

/-- Swapping independent steps preserves the final heap and both workers' own
observations, including when the workers read the same location. -/
theorem Event.commute {e f : Event} (independent : ¬ e.races f) (mem : Store) :
    let (me, xe) := e.perform mem
    let (mf, xf) := f.perform mem
    let (mef, xf') := f.perform me
    let (mfe, xe') := e.perform mf
    mef = mfe ∧ xe = xe' ∧ xf = xf' := by
  rcases e with ⟨a, x⟩
  rcases f with ⟨b, y⟩
  cases x <;> cases y
  · exact ⟨rfl, rfl, rfl⟩
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inr rfl⟩
    simp [perform, h]
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inl rfl⟩
    simp [perform, Ne.symm h]
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inl rfl⟩
    refine ⟨?_, rfl, rfl⟩
    funext z
    by_cases az : z = a <;> by_cases bz : z = b <;> simp_all [perform]

def step? (sizes : Layout) (mem : Store) (e : Event) : Option (Store × Nat) := do
  let size ← sizes[e.addr.1]?
  if e.addr.2 < size then some (e.perform mem) else none

theorem event_noFault {sizes : Layout} (mem : Store) {l : Loan} {e : Event}
    (hf : l.span.fits sizes) (he : l.covers e) : step? sizes mem e = some (e.perform mem) := by
  obtain ⟨i, hi, haddr, _⟩ := he
  unfold Span.fits at hf
  cases hsize : sizes[l.span.alloc]? with
  | none => simp [hsize] at hf
  | some cap =>
    simp [hsize] at hf
    have hbound : l.span.start + i < cap := by omega
    simp [step?, ← haddr, Span.addr, hsize, hbound]

theorem access_noFault {sizes : Layout} (mem : Store) {l : Loan} {op : Instr}
    (hf : l.span.fits sizes) (hi : l.allows op) :
    ∃ next result, step? sizes mem (op.erase l) = some (next, result) :=
  ⟨_, _, event_noFault mem hf ⟨op.index, hi.1, rfl, hi.2⟩⟩

def run? (sizes : Layout) (mem : Store) : List Event → Option Store
  | [] => some mem
  | e :: tail => do
    let (next, _) ← step? sizes mem e
    run? sizes next tail

/-- A scheduler chooses which branch to step while preserving each branch's order. -/
inductive Interleave {α : Type} : List α → List α → List α → Prop where
  | nil : Interleave [] [] []
  | left : Interleave xs ys zs → Interleave (x :: xs) ys (x :: zs)
  | right : Interleave xs ys zs → Interleave xs (y :: ys) (y :: zs)

theorem Interleave.mem_source {xs ys zs : List α} (hs : Interleave xs ys zs)
    {x : α} (hx : x ∈ zs) : x ∈ xs ∨ x ∈ ys := by
  induction hs with
  | nil => simp at hx
  | left h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (by simp)
    · rcases ih hx with hl | hr
      · exact .inl (List.mem_cons_of_mem _ hl)
      · exact .inr hr
  | right h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (by simp)
    · rcases ih hx with hl | hr
      · exact .inl hl
      · exact .inr (List.mem_cons_of_mem _ hr)

/-- The parent of a fork contributes no operations until both children join. This
relation is defined for raw programs whether or not the checker accepts them. -/
inductive Trace : Program → Loan → List Event → Prop where
  | skip : Trace .skip l []
  | access : Trace (.access op) l [op.erase l]
  | seq : Trace p l xs → Trace q l ys → Trace (.seq p q) l (xs ++ ys)
  | fork : Trace p a xs → Trace q b ys → Interleave xs ys zs → Trace (.fork a p b q) l zs

theorem Trace.mem_events {p : Program} {l : Loan} {xs : List Event} (tr : Trace p l xs)
    {e : Event} (he : e ∈ xs) : e ∈ p.events l := by
  induction tr with
  | skip => exact he
  | access => exact he
  | seq _ _ ih jh => exact List.mem_append.mpr ((List.mem_append.mp he).imp ih jh)
  | fork _ _ sh ih jh => exact List.mem_append.mpr ((sh.mem_source he).imp ih jh)

theorem Program.noFault (p : Program) (l : Loan) {sizes : Layout}
    (admitted : p.checkRoot sizes l = true) {xs : List Event} (tr : Trace p l xs) (mem : Store) :
    ∃ finalMem, run? sizes mem xs = some finalMem := by
  obtain ⟨live, accepted⟩ : l.span.fits sizes ∧ p.check l = true := by
    simpa [Program.checkRoot] using admitted
  have allCover : ∀ e ∈ xs, l.covers e :=
    fun e he => (p.sound l accepted).2 e (tr.mem_events he)
  clear tr
  induction xs generalizing mem with
  | nil => exact ⟨mem, rfl⟩
  | cons e tail ih =>
    have hs := event_noFault mem live (allCover e (by simp))
    simpa [run?, hs] using ih (e.perform mem).1
      (fun x hx => allCover x (List.mem_cons_of_mem _ hx))

/-- Every event of a checked read-only trace leaves its heap intact. If two
    heaps agree on the granted cells, that step returns the same word on both. -/
theorem Trace.read_observation {sizes : Layout} {s : Span} {p : Program}
    (typed : p.checkRoot sizes ⟨s, .read⟩ = true) (tr : Trace p ⟨s, .read⟩ xs)
    (inTrace : e ∈ xs) (agree : ∀ i, i < s.len → m (s.addr i) = n (s.addr i)) :
    ∃ v, step? sizes m e = some (m, v) ∧ step? sizes n e = some (n, v) := by
  obtain ⟨fits, accepted⟩ : s.fits sizes ∧ p.check ⟨s, .read⟩ = true := by
    simpa [Program.checkRoot] using typed
  have covered := (p.sound ⟨s, .read⟩ accepted).2 e (tr.mem_events inTrace)
  rw [event_noFault m fits covered, event_noFault n fits covered]
  obtain ⟨i, inside, addr, granted⟩ := covered
  rcases e with ⟨a, act⟩
  cases act with
  | store w => simp [Loan.grants, Action.mode] at granted
  | load =>
    refine ⟨m a, rfl, ?_⟩
    change s.addr i = a at addr
    have same : m a = n a := by
      rw [← addr]
      exact agree i inside
    simp [Event.perform, same]

/-- Read a word at an index relative to the start of a span. -/
def Span.readAt (s : Span) (m : Store) (i : Nat) : Option Nat :=
  if i < s.len then some (m (s.addr i)) else none

theorem readAt_matches_step {s : Span} (fits : s.fits sizes) (valid : i < s.len) :
    step? sizes m ((⟨i, .load⟩ : Instr).erase ⟨s, .read⟩) =
      (s.readAt m i).map (m, ·) := by
  have cover : (⟨s, .read⟩ : Loan).covers ((⟨i, .load⟩ : Instr).erase ⟨s, .read⟩) :=
    ⟨i, valid, rfl, Or.inr rfl⟩
  rw [event_noFault m fits cover]
  simp [Span.readAt, valid, Instr.erase, Event.perform]

/-- A client given just a relative read operation can choose its next index
    from earlier results. Equal slices at different backing addresses present
    the same read function, including out-of-range requests. -/
theorem read_query_agrees {s t : Span} {m n : Store} (query : (Nat → Option Nat) → α)
    (lengths : s.len = t.len)
    (same : ∀ i, i < s.len → m (s.addr i) = n (t.addr i)) :
    query (s.readAt m) = query (t.readAt n) := by
  apply congrArg query
  funext i
  by_cases valid : i < s.len <;> simp [Span.readAt, ← lengths, valid, same]

/-- The guarded offset used by the native word-buffer example fits the owner
    and computes the mathematical address without machine-word wraparound. -/
theorem word_offset {start count index cap : UInt64} (base : start ≤ cap)
    (extent : count ≤ cap - start) (inside : index < count) :
    (start + index).toNat = start.toNat + index.toNat ∧ start + index < cap := by
  have bound := UInt64.le_iff_toNat_le.mp base
  have room := UInt64.le_iff_toNat_le.mp extent
  rw [UInt64.toNat_sub_of_le _ _ base] at room
  have off := UInt64.lt_iff_toNat_lt.mp inside
  have absolute : start.toNat + index.toNat < cap.toNat := by omega
  have width : cap.toNat < 2 ^ 64 := cap.toNat_lt_size
  have exactSum : (start + index).toNat = start.toNat + index.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans absolute width)]
  exact ⟨exactSum, UInt64.lt_iff_toNat_lt.mpr (exactSum ▸ absolute)⟩

namespace Examples

private def view (start len : Nat) (m : Mode := .write) : Loan := ⟨⟨0, start, len⟩, m⟩
private def put (n : Nat) : Program := .access ⟨0, .store n⟩
private def get (i : Nat) : Program := .access ⟨i, .load⟩

-- The two children of the nested fork write cells 2 and 3. The parent rereads
-- cell 3 only after the outer fork joins. One sibling holds a zero-length view.
private def nested : Program :=
  .seq (.fork (view 2 2) (.fork (view 2 1) (put 11) (view 3 1) (put 22))
              (view 3 0) .skip)
       (get 1)

example : nested.checkRoot #[4] (view 2 2) = true := by decide
example : nested.checkRoot #[3] (view 2 2) = false := by decide
example : (.fork (view 1 3 .read) (get 2) (view 2 2 .read) (get 1) : Program).checkRoot
    #[5] (view 1 4) = true := by decide

-- An exclusive parent cannot be used as a sibling of the child that edits its cell.
example : (.fork (view 2 2) (get 1) (view 3 1) (put 1) : Program).checkRoot
    #[4] (view 2 2) = false := by decide
-- A wider allocation table gives no authority to manufacture a loan into another block.
example : (.fork ⟨⟨1, 0, 1⟩, .write⟩ (put 1) (view 0 0) .skip : Program).checkRoot
    #[4, 4] (view 0 4) = false := by decide
example : (.fork (view 2 2) (put 1) (view 4 0) .skip : Program).checkRoot
    #[4] (view 2 2 .read) = false := by decide
example : (get 2).checkRoot #[20] (view 2 2) = false := by decide
example : (view 2 2).span.split? 3 = none := by decide

-- Bypassing the alias check lets scheduling order change the observed word.
private def aliasResult (first second : Nat) :=
  (run? #[4] (fun _ => 0)
    [⟨(view 2 2).span.addr 1, .store first⟩,
     ⟨(view 3 1).span.addr 0, .store second⟩]).map (fun mem => mem (0, 3))

example : aliasResult 11 22 = some 22 ∧ aliasResult 22 11 = some 11 := by decide
example : (run? #[3] (fun _ => 0) [⟨(0, 3), .load⟩]).isNone = true := by decide

-- An empty block may sit at the exclusive end of an 8-bit address space.
private def adjacent : Placement := ⟨#[1, 1, 0], fun i => 248 + 4 * i, 4, 256⟩
example : adjacent.valid ∧ adjacent.byte (1, 0) 3 = 255 := by decide

-- Distinct logical IDs alone do not protect the ABI from overlapping base pointers.
private def overlay : Placement := ⟨#[1, 1], fun _ => 20, 4, 256⟩
example : ¬ overlay.valid ∧ overlay.byte (0, 0) 3 = overlay.byte (1, 0) 3 := by decide

-- An unchecked length can carry an element address across the machine word boundary.
private def wrap : Placement := ⟨#[2], fun _ => 252, 4, 256⟩
example : ¬ wrap.valid ∧ BitVec.ofNat 8 (wrap.byte (0, 1) 0) = 0 := by decide

end Examples

end Vive.Memory
