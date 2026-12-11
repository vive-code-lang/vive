-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Inputs
import Std.Data.HashSet.Lemmas

/-!
# Exact domains of service launch configurations

A path constrains individual Boolean flags and comparisons against
the single optional denial key. Each domain has a representative.
Splitting on an unresolved comparison produces two inhabited domains
that partition the original domain.
-/
namespace Vive.Compiler.Service.Launch
open Runtime.Service (RunOptions)
abbrev Key := Nat × Nat

inductive Flag where
  | allocation | branch | channelIO | cancel | deliver | ack
  deriving DecidableEq

def Flag.read (c : RunOptions) : Flag → Bool
  | .allocation => c.allocation
  | .branch => c.branch
  | .channelIO => c.channelIO
  | .cancel => c.cancel
  | .deliver => c.deliver
  | .ack => c.ack

def Flag.set (c : RunOptions) (b : Bool) : Flag → RunOptions
  | .allocation => {c with allocation := b}
  | .branch => {c with branch := b}
  | .channelIO => {c with channelIO := b}
  | .cancel => {c with cancel := b}
  | .deliver => {c with deliver := b}
  | .ack => {c with ack := b}

@[simp] private theorem read_set (i j : Flag) : j.read (i.set c b) = if i = j then b else j.read c := by
  cases i <;> cases j <;> rfl

@[simp] private theorem deny_set (i : Flag) : (i.set c b).deny = c.deny := by cases i <;> rfl

@[simp] private theorem read_deny (i : Flag) : i.read {c with deny := d} = i.read c := by cases i <;> rfl

inductive Test where
  | flag (field : Flag)
  | deny (key : Key)

def Test.read (c : RunOptions) : Test → Bool
  | .flag i => i.read c
  | .deny k => c.deny == some k

/-- A global allocation failure refuses every bank independently of its key. -/
def Test.needed (c : RunOptions) : Test → Bool
  | .flag _ => true
  | .deny _ => c.allocation

/-- A denial question asks whether this bank is refused. -/
def Test.response (c : RunOptions) : Test → Bool
  | .flag i => i.read c
  | .deny key => !c.allocation || (Test.deny key).read c

structure Domain where
  value : RunOptions := {}
  fixed : Flag → Bool := fun _ => false
  except : Std.HashSet Key := {}

namespace Domain

private def permitted (denial : Option Key) (excluded : Std.HashSet Key) (setting : Option Key) :=
  match denial with
  | some k => setting = some k
  | none => ∀ k ∈ excluded, setting ≠ some k

def has (s : Domain) (c : RunOptions) :=
  (∀ i, s.fixed i → i.read c = i.read s.value) ∧ permitted s.value.deny s.except c.deny

theorem contains (s : Domain) : s.has s.value := by
  refine ⟨fun _ _ => rfl,?_⟩
  cases s.value.deny <;> simp [permitted]

theorem initially (c : RunOptions) : ({} : Domain).has c := by simp [has,permitted]

def fixedAt (s : Domain) : Test → Bool
  | .flag i => s.fixed i
  | .deny k => (!s.value.allocation && s.fixed .allocation) || (s.value.deny.isSome || decide (k ∈ s.except))

/-- A decision must agree throughout the domain if any launch consults it. -/
def uniform (s : Domain) (k : Test) :=
  ∀ c d, s.has c → s.has d → k.needed c → k.read c = k.read d

variable {s t : Domain}

theorem resolved (yes : s.fixedAt k) : s.uniform k := by
  rintro c d ⟨left,lc⟩ ⟨right,rd⟩ enabled
  cases k with
  | flag i => exact (left i yes).trans (right i yes).symm
  | deny key =>
    rcases Bool.or_eq_true_iff.mp yes with disabled | known
    · obtain ⟨off,fixed⟩ := Bool.and_eq_true_iff.mp disabled
      have on : s.value.allocation = true := (left .allocation fixed).symm.trans enabled
      simp [on] at off
    simp only [Test.read]
    cases h : s.value.deny with
    | some v =>
      simp only [h,permitted] at lc rd
      rw [lc,rd]
    | none =>
      simp only [h,permitted] at lc rd
      have member : key ∈ s.except := by simpa [h] using known
      rw [beq_eq_false_iff_ne.mpr (lc _ member),beq_eq_false_iff_ne.mpr (rd _ member)]

def pick (s : Domain) (k : Test) (b : Bool) : Domain :=
  match k with
  | .flag i => {s with value := i.set s.value b, fixed := fun j => if i = j then true else s.fixed j}
  | .deny key =>
    if b then {s with value := {s.value with deny := some key}}
    else {s with except := s.except.insert key}

theorem choice (s : Domain) (unset : s.fixedAt k = false) (b) :
    (s.pick k b).has c ↔ s.has c ∧ k.read c = b := by
  cases k with
  | flag i =>
    change s.fixed i = false at unset
    simp only [has,pick,Test.read,read_set,deny_set]
    constructor
    · rintro ⟨all,ok⟩
      refine ⟨⟨?_,ok⟩,?_⟩
      · intro j h
        have neq : i ≠ j := by rintro rfl; simp [unset] at h
        simpa [neq] using all j (by simp [neq,h])
      · simpa using all i (by simp)
    · rintro ⟨⟨all,ok⟩,eq⟩
      refine ⟨fun j seen => ?_,ok⟩
      by_cases h : i = j
      · subst j; simpa using eq
      · simpa [h] using all j (by simpa [h] using seen)
  | deny key =>
    have none_ : s.value.deny = none ∧ key ∉ s.except := by
      simpa using (Bool.or_eq_false_iff.mp unset).2
    cases b
    · simp only [has,pick,Bool.false_eq_true,↓reduceIte,Test.read,none_.1,permitted,Std.HashSet.mem_insert,beq_iff_eq,beq_eq_false_iff_ne]
      constructor
      · rintro ⟨f,d⟩
        exact ⟨⟨f,fun j e => d j (.inr e)⟩,d key (.inl rfl)⟩
      · rintro ⟨⟨f,d⟩,other⟩
        refine ⟨f,?_⟩
        rintro j (rfl | e)
        · exact other
        · exact d j e
    · simp only [has,pick,Test.read,none_.1,permitted,↓reduceIte,read_deny,beq_iff_eq]
      constructor
      · rintro ⟨flags,eq⟩
        refine ⟨⟨flags,fun v hit same => ?_⟩,eq⟩
        exact none_.2 ((Option.some.inj (same.symm.trans eq)) ▸ hit)
      · exact fun h => ⟨h.1.1,h.2⟩

def Refines (sub s : Domain) := ∀ c, sub.has c → s.has c

theorem uniform.sub (ok : s.uniform k) (smaller : Refines t s) : t.uniform k :=
  fun c d hc hd => ok c d (smaller c hc) (smaller d hd)

end Domain
end Vive.Compiler.Service.Launch
