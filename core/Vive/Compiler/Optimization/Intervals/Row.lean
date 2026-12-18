-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Transfer
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.Flow

/-! Bounds and known bits for physical slots. A formal seed can constrain
word reads alone. A typed register reader can also observe an octet,
so include its range until a successful word operation establishes a value. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference Correspondence.Frame
open SSA.WordFacts (Known Matches)
structure Fact where
  slot : Nat
  bounds : Known
  wordOnly : Bool := false
  deriving DecidableEq

abbrev Row := List Fact

def Fact.integer (slot : Nat) (bounds : Known) : Fact := ⟨slot,bounds,false⟩

def Observes (wordOnly : Bool) (s : Slots) (i : Nat) (x : UInt64) :=
  readInteger s (.reg i) = .ok x ∧ (wordOnly = true → readArg s (.reg i) = .ok x)

def Holds (facts : Row) (s : Slots) : Prop :=
  ∀ p ∈ facts, ∀ x, Observes p.wordOnly s p.slot x → Matches p.bounds x

@[inline] def find (facts : Row) (i : Nat) := facts.find? (·.slot == i)

def bound (facts : Row) : Arg → Known
  | .reg i => ((find facts i).map Fact.bounds).getD {}
  | .lit v => SSA.WordFacts.literal v

def integerBound (facts : Row) : Arg → Known
  | .reg i =>
    match find facts i with
    | none => {}
    | some f => if f.wordOnly then f.bounds.join (SSA.WordFacts.interval 0 255) else f.bounds
  | .lit v => SSA.WordFacts.literal v

theorem Holds.lookup (h : Holds facts s) (hit : find facts i = some k)
    (read : Observes k.wordOnly s i x) : Matches k.bounds x := by
  have same : k.slot = i := by simpa using List.find?_some hit
  exact h k (List.mem_of_find?_eq_some hit) _ (same.symm ▸ read)

theorem integer_of_word (read : readArg s a = .ok x) : readInteger s a = .ok x := by
  cases a with
  | lit n => exact read
  | reg i => simp [readInteger,liveAt,readArg_reg_iff.mp read,bind,Except.bind,pure,Except.pure]

theorem Holds.read (h : Holds facts s) (val : readArg s a = .ok v) : Matches (bound facts a) v := by
  cases a with
  | lit n => cases val; exact SSA.WordFacts.exact_value _
  | reg i =>
    simp only [bound]
    cases hit : find facts i
    · exact SSA.WordFacts.unknown _
    · exact h.lookup hit ⟨integer_of_word val,fun _ => val⟩

theorem octet_bound (b : UInt8) : Matches (SSA.WordFacts.interval 0 255) b.toUInt64 := by
  apply SSA.WordFacts.within UInt64.zero_le
  rw [UInt64.le_iff_toNat_le,UInt8.toNat_toUInt64]
  exact Nat.le_of_lt_succ b.toNat_lt

theorem Holds.integer (h : Holds facts s) (val : readInteger s a = .ok v) : Matches (integerBound facts a) v := by
  cases a with
  | lit n => cases val; exact SSA.WordFacts.exact_value _
  | reg i =>
    simp only [integerBound]
    cases hit : find facts i with
    | none => exact SSA.WordFacts.unknown _
    | some p =>
      dsimp only
      split
      · obtain ⟨item,slot,value⟩ := Result.bind_ok val
        cases item <;> try contradiction
        case word w =>
          cases value
          apply SSA.WordFacts.joined_left
          exact h.lookup hit ⟨val,fun _ => by simp [readArg,slot,bind,Except.bind,pure,Except.pure]⟩
        case octet b =>
          cases value
          exact SSA.WordFacts.joined_right (octet_bound b)
      · exact h.lookup hit ⟨val,fun _ => by contradiction⟩

theorem Observes.move (read : Observes onlyWord s i x) (eq : t[j]? = s[i]?) : Observes onlyWord t j x := by
  obtain ⟨item,slot,value⟩ := Result.bind_ok read.1
  have dst := liveAt_iff.mpr (Slots.present.mpr (eq.trans (Slots.present.mp (liveAt_iff.mp slot))))
  refine ⟨by simpa [readInteger,dst,bind,Except.bind] using value,fun yes => readArg_reg_iff.mpr ?_⟩
  simpa only [eq] using readArg_reg_iff.mp (read.2 yes)

def choose (fs : Row) (cmp : Cmp) (a b : Arg) : Option Bool :=
  SSA.WordFacts.compare? cmp (bound fs a) (bound fs b)

theorem Holds.choose (h : Holds facts s) (pick : choose facts cmp a b = some c)
    (l : readArg s a = .ok u) (r : readArg s b = .ok v) : cmp.eval u v = c :=
  SSA.WordFacts.comparison (h.read l) (h.read r) pick

def seed (given : Homes.Facts) : Row := given.filterMap fun
  | (i,.lit x) => some (.integer i (SSA.WordFacts.literal x))
  | _ => none

theorem started (initial : Homes.Holds facts s) : Holds (seed facts) s := by
  intro p mem v read
  obtain ⟨⟨i,a⟩,hit,same⟩ := List.mem_filterMap.mp mem
  cases a with
  | reg => contradiction
  | lit x =>
    cases same
    have eq := initial _ hit
    change liveAt s i = .ok (.word x) at eq
    have val := read.1
    simp only [readInteger,Fact.integer,eq,bind,Except.bind,pure,Except.pure] at val
    cases val
    exact SSA.WordFacts.exact_value _

/-- Retain slots common to both rows, preserving their order in the first. -/
@[inline] def common (combine : Known → Known → Known) (old new : Row) : Row :=
  old.filterMap fun p => (find new p.slot).map fun q =>
    ⟨p.slot,combine p.bounds q.bounds,p.wordOnly || q.wordOnly⟩

def join := common Known.join

theorem incoming (h : Holds fs s) : Holds (join other fs) s := by
  intro p mem v read
  obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some.mp hit
  exact SSA.WordFacts.joined_right (h.lookup found ⟨read.1,fun eq => read.2 (by simp [eq])⟩)

theorem Holds.filter {keep : Fact → Bool} (h : Holds fs s) (same : ∀ p, keep p → t[p.slot]? = s[p.slot]?) :
    Holds (fs.filter keep) t := by
  intro p mem v read
  obtain ⟨hit,ok⟩ := List.mem_filter.mp mem
  exact h _ hit _ (read.move (same _ ok).symm)

theorem Holds.append (a : Holds left s) (b : Holds right s) : Holds (left ++ right) s := by
  intro p h; exact (List.mem_append.mp h).elim (a p) (b p)

theorem empty (s : Slots) : Holds [] s := by simp [Holds]
theorem one (match_ : Matches k x) (seen : ∀ v, readInteger s (.reg i) = .ok v → v = x) :
    Holds [.integer i k] s := by
  intro p hit v read
  cases List.mem_singleton.mp hit
  rw [seen v read.1]; exact match_

end Vive.Compiler.Optimization.Intervals
