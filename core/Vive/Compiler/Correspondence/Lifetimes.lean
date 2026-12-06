-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Checkpoints

/-! Trace a value across a sequence of source actions. The first action
    can put it in a different place. Every incoming edge and any emitted
    storage rearrangement must preserve it for the rest of the interval. -/
namespace Vive.Compiler.Correspondence.Frame

open Core Reference Order

structure Lifetime where
  source : Arg
  saved : Arg
  start : Nat
  stop : Nat

namespace Lifetime
variable {initial : Slots}

def content (s : Slots) : Arg → Result Value
  | .reg i => liveAt s i
  | .lit w => .ok (.word w)

def stable (op : Op) : Arg → Bool
  | .reg i => Homes.stable op i
  | .lit _ => true

def bounded (size : Nat) : Arg → Bool
  | .reg i => i < size
  | .lit _ => true

theorem unchanged (run : Performs g dec policy s op sample ok t) (kept : stable op key = true) :
    content t key = content s key := by
  cases key with
  | lit w => rfl
  | reg i =>
    suffices t[i]? = s[i]? by simp only [content,liveAt,this]
    cases run with
    | primitive h => exact Homes.sameSlot h kept
    | scheduled h => exact Homes.sameScheduled h kept
    | denied | declined => rfl
    | returned => exact Range.call_other _ _ _ _ (by simpa [stable,Homes.stable] using kept)

def Copy (op : Op) : Arg → Arg → Prop
  | .reg src, .reg dst => op = .set dst (.reg src) ∨ op = .scalar dst (.copy src) ∨ op = .move src dst
  | .lit w, .reg dst => op = .set dst (.lit w)
  | _, _ => False

instance : Decidable (Copy op src dst) := by cases src <;> cases dst <;> unfold Copy <;> infer_instance

theorem copied (h : Performs g dec policy s op sample ok t)
    (copy : Copy op src dst) (bound : bounded s.size dst = true) : content t dst = content s src := by
  cases dst with
  | lit _ => cases src <;> contradiction
  | reg dst =>
    have bound : dst < s.size := of_decide_eq_true bound
    cases src with
    | lit w =>
      change op = .set dst (.lit w) at copy
      subst op
      cases h with
      | denied eligible => cases eligible
      | scheduled event => cases event
      | primitive ran =>
        cases ran
        exact liveAt_set_self bound _
    | reg src =>
      change liveAt t dst = liveAt s src
      rcases copy with rfl | rfl | rfl
      all_goals
        cases h
        case denied eligible => cases eligible
        case scheduled event => cases event
      all_goals
        rename_i ran
        obtain ⟨_,get,step⟩ := Result.bind_ok ran
      · obtain ⟨v,value,eq⟩ := Result.bind_ok get
        cases v <;> simp [throw,pure,Except.pure] at eq
        cases eq
        cases step
        rw [value]
        exact liveAt_set_self bound _
      · obtain ⟨_,value,eq⟩ := Result.bind_ok get
        cases eq
        cases step
        rw [value]
        exact liveAt_set_self bound _
      · cases step
        rw [get]
        exact liveAt_set_self (by simpa using bound) _

abbrev during (r : Lifetime) (i : Nat) := r.start < i ∧ i ≤ r.stop

/-- Reading a projected value directly or issuing a reference to it. -/
inductive Access where
  | field
  | loan
  deriving DecidableEq, Repr

def Access.supply (a : Access) (v : Value) := match a with
  | .field => v
  | .loan => .reference v

inductive Mode where
  | value
  | selected (kind : Access) (path : Core.PlacePath)

def Mode.load (mode : Mode) (s : Slots) (src : Arg) : Result Value :=
  match mode,src with
  | .value,_ => content s src
  | .selected kind path,.reg i => kind.supply <$> readPlace s i path
  | .selected ..,.lit _ => .error "field access requires a place"

@[simp] theorem Mode.loaded : Mode.value.load s src = content s src := rfl

def Skip (r : Lifetime) : Mode → Prop
  | .value => r.source = r.saved
  | .selected .. => False

instance : Decidable (Skip r m) := by cases m <;> unfold Skip <;> infer_instance

private theorem Skip.load (skip : Skip r m) : m.load s r.source = content s r.saved := by
  cases m with
  | value => rw [Mode.loaded,skip]
  | selected => contradiction

def Access.starts (kind : Access) (dst src : Nat) (path : Core.PlacePath) (op : Op) : Prop :=
  match kind with
  | .loan => op = .borrow dst src path
  | .field => op = .scalar dst (.project src path) ∨
      (path = {} ∧ (op = .set dst (.reg src) ∨ op = .scalar dst (.copy src)))

instance : Decidable (Access.starts kind dst src path op) := by cases kind <;> unfold Access.starts <;> infer_instance

private theorem plain_place (v : liveAt s src = .ok value) : readPlace s src {} = .ok value := by
  simp [readPlace,readRoot,readFields,v]

theorem Access.produces {kind : Access} (op_ : kind.starts dst src path op) (bound : dst < s.size)
    (ran : Performs g d policy s op sample ok t) :
    ∃ v, readPlace s src path = .ok v ∧ liveAt t dst = .ok (kind.supply v) := by
  cases kind with
  | loan =>
    subst op
    cases ran with
    | denied no => cases no
    | scheduled obs => cases obs
    | primitive h =>
      obtain ⟨x,value,eq⟩ := Result.bind_ok h
      cases eq
      exact ⟨x,value,liveAt_set_self bound _⟩
  | field =>
    rcases op_ with rfl|⟨rfl,rfl|rfl⟩
    all_goals
      cases ran with
      | denied no => cases no
      | scheduled obs => cases obs
      | primitive h =>
        obtain ⟨_,get,step⟩ := Result.bind_ok h
        obtain ⟨v,read,eq⟩ := Result.bind_ok get
        first
        | cases eq
          cases step
          first
          | exact ⟨v,read,liveAt_set_self bound _⟩
          | exact ⟨v,plain_place read,liveAt_set_self bound _⟩
        | cases v <;> simp [throw,pure,Except.pure] at eq
          cases eq
          cases step
          exact ⟨_,plain_place read,liveAt_set_self bound _⟩

def Begins (r : Lifetime) (op : Op) (mode := Mode.value) : Prop :=
  match mode,r.source,r.saved with
  | .value,_,_ => (r.source = r.saved ∧ stable op r.saved = true) ∨ Copy op r.source r.saved
  | .selected kind path,.reg src,.reg dst => kind.starts dst src path op
  | _,_,_ => False

instance : Decidable (Begins r op m) := by unfold Begins; split <;> infer_instance

private theorem Begins.load (ok : Begins r op m) (ran : Performs g d policy s op sample status t)
    (width : bounded s.size r.saved = true) : content t r.saved = m.load s r.source := by
  unfold Begins at ok
  split at ok
  · rcases ok with ⟨eq,held⟩|copy
    · rw [Mode.loaded,eq]; exact unchanged ran held
    · exact copied ran copy width
  · rename_i kind path src dst source saved
    rw [source,saved]
    have inside : dst < s.size := by simpa [saved,bounded] using width
    obtain ⟨v,get,put⟩ := kind.produces ok inside ran
    rw [content,Mode.load,get]
    exact put
  · contradiction

def Protects (r : Lifetime) (i : Nat) (ins : Instr) (mode := Mode.value) : Prop :=
  match ins with
  | .jump j => r.during j → r.during i ∨ i = r.start ∧ r.Skip mode
  | .step op y n => (r.during y ∨ r.during n) →
    (r.during i ∧ stable op r.saved = true) ∨ (i = r.start ∧ r.Begins op mode)
  | _ => True

instance : Decidable (Protects r i ins mode) := by
  cases ins <;> unfold Protects <;> infer_instance

abbrev Valid (r : Lifetime) (p : Order.Program) (size : Nat) (mode := Mode.value) :=
  r.start < r.stop ∧ bounded size r.saved = true ∧
    ∀ i ∈ List.range p.schedule.code.size, r.Protects i p.schedule.code[i]! mode

private theorem Valid.atPC (v : Valid r p size mode) (site : p.read pc = some ins) : r.Protects pc ins mode := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  simpa only [getElem!_pos p.schedule.code pc bound,eq] using v.2.2 pc (List.mem_range.mpr bound)

def point (r : Lifetime) (mode := Mode.value) : Checkpoint :=
  ⟨r.start,r.stop,fun i s => if i = r.start then mode.load s r.source else content s r.saved⟩

theorem loadFirst (r : Lifetime) (mode : Mode) : (r.point mode).value r.start = fun s => mode.load s r.source := by simp [point]

theorem atFirst (r : Lifetime) : r.point.value r.start = fun s => content s r.source := r.loadFirst .value

private theorem inside {r : Lifetime} (h : r.during i) : (r.point mode).value i = fun s => content s r.saved := by
  simp [point,Nat.ne_of_gt h.1]

theorem Valid.point (v : Valid r p size mode)
    (safe : ∀ i op, extra i op = true → r.during i → stable op r.saved = true) :
    (r.point mode).Valid size (Edge p.graph dec p.read extra policy) := by
  intro i j s t bound edge left right
  have current : r.during j := ⟨left,right⟩
  rw [inside current]
  change (r.start ≤ i ∧ i ≤ r.stop) ∧ _
  have older := fun (u : r.during i) => And.intro (Nat.le_of_lt u.1) u.2
  cases edge with
  | jump hit =>
    rcases v.atPC hit current with prev|⟨rfl,eq⟩
    · exact ⟨older prev,by rw [inside prev]⟩
    · exact ⟨⟨by simp, Nat.le_of_lt v.1⟩,by rw [loadFirst]; exact (eq.load).symm⟩
  | act hit ran =>
    rcases v.atPC hit (by split at current <;> first | exact .inl current | exact .inr current) with ⟨prev,held⟩|⟨rfl,begin_⟩
    · rw [inside prev]
      exact ⟨older prev,unchanged ran held⟩
    · refine ⟨⟨by simp,Nat.le_of_lt v.1⟩,?_⟩
      rw [loadFirst]
      exact begin_.load ran (by rw [bound]; exact v.2.1)
  | insert permit ran =>
    rw [inside current]
    exact ⟨older current,unchanged ran (safe _ _ permit current)⟩

/-- In the same history, the value at any visit within the interval
    came from its start, before the intervening operand evaluations. -/
theorem Valid.saved (v : Valid r p initial.size)
    (safe : ∀ i op, extra i op = true → r.during i → stable op r.saved = true)
    (ran : History p.graph dec p.read extra policy initial i s log) (during_ : r.during i) :
    ∃ xs u, xs <+: log ∧ History p.graph dec p.read extra policy initial r.start u xs ∧
      content s r.saved = content u r.source := by
  obtain ⟨seen,all⟩ := ran.points
  obtain ⟨past,pref,same⟩ := all.at_ r.point (v.point safe) ⟨Nat.le_of_lt during_.1,during_.2⟩
  change _ = r.point.value r.start _ at same
  rw [atFirst,inside during_] at same
  exact ⟨_,_,pref,past,same⟩

/-- Extra actions must preserve a live saved copy. Only instructions
    occurring as legal storage rearrangements in the worker matter. -/
def Holds (r : Lifetime) (p : Order.Program) : Instr → Prop
  | .step op .. => transfer p.script op = true → stable op r.saved = true
  | _ => True

instance : Decidable (Holds r p ins) := by
  cases ins <;> unfold Holds <;> infer_instance

/-- Inserted storage transfers preserve every outstanding loan.
    Its later release is outside this lexical interval. -/
abbrev Protected (r : Lifetime) (p : Order.Program) :=
  ∃ u ∈ p.script.loans, u.start ≤ r.start ∧ r.stop ≤ u.stop ∧ r.saved = .reg u.saved

abbrev Transfers (r : Lifetime) (p : Order.Program) (q : CheckedProc) :=
  Protected r p ∨ ∀ ins ∈ q.code.toList, Holds r p ins

theorem Transfers.preserves (extra : Transfers r p q) :
    ∀ i op, emitted p q i op = true → r.during i → stable op r.saved = true := by
  intro i op allow active
  obtain ⟨perm,y,n,found⟩ := emitted_iff.mp allow
  obtain ⟨ordinary,keep⟩ := Bool.and_eq_true_iff.mp perm
  rcases extra with ⟨u,member,lo,hi,eq⟩ | all
  · rw [eq]
    exact of_decide_eq_true keep u (List.mem_append_left _ member)
      ⟨Nat.lt_of_le_of_lt lo active.1, Nat.le_trans active.2 hi⟩
  · exact all _ found ordinary

/-- The saved slot holds the same value from the result of the first
    instruction until the input of the last one. -/
abbrev Retained (r : Lifetime) (p : Order.Program) (q : CheckedProc) :=
  (∀ i ∈ List.range p.schedule.code.size, r.during i → r.Protects i p.schedule.code[i]!) ∧ Transfers r p q

theorem Retained.keeps (stay : Retained r p q) (src : SourceTick p q policy i s before j t log)
    (prior : r.during i) (next : r.during j) : content t r.saved = content s r.saved := by
  cases src with
  | stay | jump => rfl
  | localTransfer ok ran => exact unchanged ran (stay.2.preserves _ _ ok prior)
  | act hit ran =>
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    have valid := stay.1 i (List.mem_range.mpr bound) prior
    rw [getElem!_pos p.schedule.code i bound,eq] at valid
    have use := valid (by split at next; exact .inl next; exact .inr next)
    rcases use with ⟨_,fixed⟩ | ⟨at_,_⟩
    · exact unchanged ran fixed
    · exact (Nat.ne_of_gt prior.1 at_).elim

abbrev Available (r : Lifetime) (p : Order.Program) (q : CheckedProc) (mode := Mode.value) :=
  (r.start = r.stop ∧ r.Skip mode) ∨
    Valid r p q.decl.slots.length mode ∧ Transfers r p q

theorem Available.le (v : Available r p q mode) : r.start ≤ r.stop :=
  v.elim (fun h => Nat.le_of_eq h.1) (fun h => Nat.le_of_lt h.1.1)

theorem Available.atLast (v : Available r p q mode) : (r.point mode).value r.stop = fun s => content s r.saved := by
  rcases v with ⟨h,e⟩|⟨v,_⟩
  · rw [←h,loadFirst]
    funext s
    exact e.load
  · exact inside ⟨v.1,Nat.le_refl _⟩

theorem Available.point (v : Available r p q mode) :
    (r.point mode).Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  rcases v with ⟨h,_⟩|⟨valid,extra⟩
  · intro i j s t _ _ lo hi
    change r.start < j at lo
    change j ≤ r.stop at hi
    omega
  · exact valid.point extra.preserves

/-- Crossing the first position of a field access requires actually
    reading the selected value. Every later position until publication
    holds the corresponding initialized operand. -/
private theorem Begins.issues {kind : Access} (h : Begins r op (.selected kind path))
    (width : bounded s.size r.saved = true) (ran : Performs g d policy s op sample ok t) :
    ∃ v, (Mode.selected kind path).load s r.source = .ok (kind.supply v) := by
  unfold Begins at h
  cases src : r.source <;> cases dst : r.saved <;> simp only [src,dst] at h
  obtain ⟨v,get,_⟩ := Access.produces h (by simpa [dst,bounded] using width) ran
  exact ⟨v,by simp [Mode.load,get]; rfl⟩

theorem Available.issues {kind : Access} (v : Available r p q (.selected kind path)) (width : initial.size = q.decl.slots.length)
    (visit : Projected p q policy initial pc out events) (live : r.during pc) :
    ∃ x, content out r.saved = .ok (kind.supply x) := by
  obtain empty|⟨h,_⟩ := (show Available r p q (.selected kind path) from v)
  · exact empty.2.elim
  have next {i j : Nat} {s t : Slots} (size : s.size = q.decl.slots.length)
      (edge : Edge p.graph q.decl p.read (emitted p q) policy i s j t) (inside_ : r.during j)
      (known : r.during i → ∃ x, content s r.saved = .ok (kind.supply x)) :
      ∃ x, content t r.saved = .ok (kind.supply x) := by
    obtain ⟨⟨lo,hi⟩,same⟩ := v.point size edge inside_.1 inside_.2
    rw [inside inside_] at same
    by_cases here : i = r.start
    · subst i
      rw [loadFirst] at same
      cases edge with
      | act hit ran =>
        rcases h.atPC hit (by split at inside_ <;> first | exact .inl inside_ | exact .inr inside_) with ⟨prev,_⟩|⟨_,begin_⟩
        · exact (Nat.lt_irrefl _ prev.1).elim
        · obtain ⟨x,get⟩ := begin_.issues (by rw [size]; exact h.2.1) ran
          exact ⟨x,same.trans get⟩
      | jump hit =>
        rcases h.atPC hit inside_ with prev|⟨_,skip⟩
        · exact (Nat.lt_irrefl _ prev.1).elim
        · exact skip.elim
      | insert => exact (Nat.lt_irrefl _ inside_.1).elim
    · have prior : r.during i := ⟨Nat.lt_of_le_of_ne lo (Ne.symm here),hi⟩
      rw [inside prior] at same
      obtain ⟨x,get⟩ := known prior
      exact ⟨x,same.trans get⟩
  induction visit with
  | start => exact (Nat.not_lt_zero _ live.1).elim
  | jump past hit ih => exact next (past.size.trans width) (.jump hit) live ih
  | act past hit ran ih => exact next (past.size.trans width) (.act hit ran) live ih
  | localTransfer past ok ran ih => exact next (past.size.trans width) (.insert ok ran) live ih

def Mode.Initialized (mode : Mode) (s : Slots) (src : Arg) :=
  ∀ kind path, mode = .selected kind path → ∃ v, mode.load s src = .ok (kind.supply v)

end Lifetime
end Vive.Compiler.Correspondence.Frame
