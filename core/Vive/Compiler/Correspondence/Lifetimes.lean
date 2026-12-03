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

private theorem unchanged (run : Performs g dec policy s op sample ok t) (kept : stable op key = true) :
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

private theorem copied (h : Performs g dec policy s op sample ok t)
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

abbrev Begins (r : Lifetime) (op : Op) :=
  (r.source = r.saved ∧ stable op r.saved = true) ∨ Copy op r.source r.saved

def Protects (r : Lifetime) (i : Nat) : Instr → Prop
  | .jump j => r.during j → r.during i ∨ i = r.start ∧ r.source = r.saved
  | .step op y n => (r.during y ∨ r.during n) →
    (r.during i ∧ stable op r.saved = true) ∨ (i = r.start ∧ r.Begins op)
  | _ => True

instance : Decidable (Protects r i ins) := by
  cases ins <;> unfold Protects <;> infer_instance

abbrev Valid (r : Lifetime) (p : Order.Program) (size : Nat) :=
  r.start < r.stop ∧ bounded size r.saved = true ∧
    ∀ i ∈ List.range p.schedule.code.size, r.Protects i p.schedule.code[i]!

private theorem Valid.atPC (v : Valid r p size) (site : p.read pc = some ins) : r.Protects pc ins := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  simpa only [getElem!_pos p.schedule.code pc bound,eq] using v.2.2 pc (List.mem_range.mpr bound)

def point (r : Lifetime) : Checkpoint :=
  ⟨r.start,r.stop,fun i s => content s (if i = r.start then r.source else r.saved)⟩

theorem atFirst (r : Lifetime) : r.point.value r.start = fun s => content s r.source := by simp [point]

private theorem inside {r : Lifetime} (h : r.during i) : r.point.value i = fun s => content s r.saved := by
  simp [point,Nat.ne_of_gt h.1]

theorem Valid.point (v : Valid r p size)
    (safe : ∀ i op, extra i op = true → r.during i → stable op r.saved = true) :
    r.point.Valid size (Edge p.graph dec p.read extra policy) := by
  intro i j s t bound edge left right
  have current : r.during j := ⟨left,right⟩
  rw [inside current]
  change (r.start ≤ i ∧ i ≤ r.stop) ∧ _
  have older := fun (u : r.during i) => And.intro (Nat.le_of_lt u.1) u.2
  cases edge with
  | jump hit =>
    rcases v.atPC hit current with prev|⟨rfl,eq⟩
    · exact ⟨older prev,by rw [inside prev]⟩
    · exact ⟨⟨by simp, Nat.le_of_lt v.1⟩,by rw [atFirst,eq]⟩
  | act hit ran =>
    rcases v.atPC hit (by split at current <;> first | exact .inl current | exact .inr current) with ⟨prev,held⟩|⟨rfl,begin_⟩
    · rw [inside prev]
      exact ⟨older prev,unchanged ran held⟩
    · refine ⟨⟨by simp,Nat.le_of_lt v.1⟩,?_⟩
      rw [atFirst]
      rcases begin_ with ⟨eq,held⟩|copy
      · rw [eq]; exact unchanged ran held
      · exact copied ran copy (by rw [bound]; exact v.2.1)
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

abbrev Available (r : Lifetime) (p : Order.Program) (q : CheckedProc) :=
  (r.start = r.stop ∧ r.source = r.saved) ∨
    Valid r p q.decl.slots.length ∧ ∀ ins ∈ q.code.toList, Holds r p ins

theorem Available.le (v : Available r p q) : r.start ≤ r.stop :=
  v.elim (fun h => Nat.le_of_eq h.1) (fun h => Nat.le_of_lt h.1.1)

theorem Available.atLast (v : Available r p q) : r.point.value r.stop = fun s => content s r.saved := by
  rcases v with ⟨h,e⟩|⟨v,_⟩
  · rw [←h,atFirst,e]
  · exact inside ⟨v.1,Nat.le_refl _⟩

theorem Available.point (v : Available r p q) :
    r.point.Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  rcases v with ⟨h,_⟩|⟨valid,extra⟩
  · intro i j s t _ _ lo hi
    change r.start < j at lo
    change j ≤ r.stop at hi
    omega
  · refine valid.point ?_
    intro i op allowed _
    obtain ⟨perm,y,n,found⟩ := emitted_iff.mp allowed
    exact extra _ found (Bool.and_eq_true_iff.mp perm).1

end Lifetime
end Vive.Compiler.Correspondence.Frame
