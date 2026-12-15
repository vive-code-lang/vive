-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Transfer
import Vive.Compiler.Optimization.Flow

/-! Sparse intervals and masks for physical word operands. A fact
    describes the value if the slot is read as a word. Initialization
    belongs to the typing and occupancy analysis. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference Correspondence.Frame
open SSA.WordFacts (Known Matches)
abbrev Fact := Nat × Known
abbrev Row := List Fact

/-- Typed operations can read an octet or a word. Each bound must also
    hold when the next consumer reinterprets the integer. -/
def Holds (facts : Row) (s : Slots) : Prop :=
  ∀ p ∈ facts, ∀ x, readInteger s (.reg p.1) = .ok x → Matches p.2 x

def bound (facts : Row) : Arg → Known
  | .reg i => (facts.lookup i).getD {}
  | .lit v => SSA.WordFacts.literal v

private theorem Holds.lookup (h : Holds facts s) (hit : facts.lookup i = some k)
    (read : readInteger s (.reg i) = .ok x) : Matches k x := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  exact h (i,k) (by simp) _ read

theorem Holds.integer (h : Holds facts s) (val : readInteger s a = .ok v) : Matches (bound facts a) v := by
  cases a with
  | lit n => cases val; exact SSA.WordFacts.exact_value _
  | reg i =>
    simp only [bound]
    cases hit : facts.lookup i
    · exact SSA.WordFacts.unknown _
    · exact h.lookup hit val

theorem integer_of_word (read : readArg s a = .ok x) : readInteger s a = .ok x := by
  cases a with
  | lit n => exact read
  | reg i => simp [readInteger,liveAt,readArg_reg_iff.mp read,bind,Except.bind,pure,Except.pure]

theorem Holds.read (h : Holds facts s) (val : readArg s a = .ok v) : Matches (bound facts a) v :=
  h.integer (integer_of_word val)

private theorem integer_same (eq : t[i]? = s[i]?) : readInteger t (.reg i) = readInteger s (.reg i) := by
  simp only [readInteger,liveAt,eq]

def choose (fs : Row) (cmp : Cmp) (a b : Arg) : Option Bool :=
  SSA.WordFacts.compare? cmp (bound fs a) (bound fs b)

theorem Holds.choose (h : Holds facts s) (pick : choose facts cmp a b = some c)
    (l : readArg s a = .ok u) (r : readArg s b = .ok v) : cmp.eval u v = c :=
  SSA.WordFacts.comparison (h.read l) (h.read r) pick

def seed (given : Homes.Facts) : Row := given.filterMap fun
  | (i,.lit x) => some (i,SSA.WordFacts.literal x)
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
    simp only [readInteger,eq,bind,Except.bind,pure,Except.pure] at read
    cases read
    exact SSA.WordFacts.exact_value _

/-- Retain slots common to both rows, preserving their order in the first. -/
@[inline] def common (combine : Known → Known → Known) (old new : Row) :=
  old.filterMap fun (i,k) => (new.lookup i).map fun v => (i,combine k v)

/-- Cover both incoming ranges and keep only bit claims they share. -/
def join := common Known.join

theorem incoming (h : Holds fs s) : Holds (join other fs) s := by
  intro p mem v read
  obtain ⟨⟨i,k⟩,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some.mp hit
  exact SSA.WordFacts.joined_right (h.lookup found read)

theorem Holds.filter {keep : Fact → Bool} (h : Holds fs s) (same : ∀ p, keep p → t[p.1]? = s[p.1]?) :
    Holds (fs.filter keep) t := by
  intro p mem v read
  obtain ⟨hit,ok⟩ := List.mem_filter.mp mem
  exact h _ hit _ ((integer_same (same _ ok)).symm.trans read)

theorem Holds.append (a : Holds left s) (b : Holds right s) : Holds (left ++ right) s := by
  intro p h; exact (List.mem_append.mp h).elim (a p) (b p)

theorem empty (s : Slots) : Holds [] s := by simp [Holds]
theorem one (match_ : Matches k x) (seen : ∀ v, readInteger s (.reg i) = .ok v → v = x) :
    Holds [(i,k)] s := by
  intro p hit v read
  cases List.mem_singleton.mp hit
  rw [seen v read]; exact match_

end Vive.Compiler.Optimization.Intervals
