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

def Holds (facts : Row) (s : Slots) : Prop :=
  ∀ p ∈ facts, ∀ x, readArg s (.reg p.1) = .ok x → Matches p.2 x

def bound (facts : Row) : Arg → Known
  | .reg i => ((facts.find? (·.1 == i)).map Prod.snd).getD {}
  | .lit v => SSA.WordFacts.literal v

theorem Holds.read (h : Holds facts s) (val : readArg s a = .ok v) : Matches (bound facts a) v := by
  cases a with
  | lit n => cases val; exact SSA.WordFacts.exact_value _
  | reg i =>
    simp only [bound]
    cases hit : facts.find? (·.1 == i)
    · exact SSA.WordFacts.unknown _
    · rename_i picked
      have same := List.find?_some hit
      simp only [beq_iff_eq] at same
      rw [←same] at val
      exact h _ (List.mem_of_find?_eq_some hit) _ val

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
    simp [readArg,eq,bind,Except.bind,pure,Except.pure] at read
    subst v
    exact SSA.WordFacts.exact_value _

/-- At joins only common slots remain. Their interval covers both
    incoming ranges and only common bit claims survive. -/
def join (old new : Row) := old.filterMap fun p =>
  (new.find? (·.1 == p.1)).map fun q => (p.1,p.2.join q.2)

theorem incoming (h : Holds fs s) : Holds (join other fs) s := by
  intro p mem v read
  obtain ⟨t,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some.mp hit
  have same := List.find?_some found
  simp only [beq_iff_eq] at same
  have rv : readArg s (.reg q.1) = .ok v := by rw [same]; exact read
  exact SSA.WordFacts.joined_right (h _ (List.mem_of_find?_eq_some found) _ rv)

theorem preserved {keep : Nat → Bool} (h : Holds fs s) (same : ∀ i, keep i → t[i]? = s[i]?) :
    Holds (fs.filter fun f => keep f.1) t := by
  intro p mem v read
  obtain ⟨hit,ok⟩ := List.mem_filter.mp mem
  have val : readArg t (.reg p.1) = readArg s (.reg p.1) := by simp only [readArg,liveAt,same _ ok]
  exact h _ hit _ (val ▸ read)

theorem Holds.append (a : Holds left s) (b : Holds right s) : Holds (left ++ right) s := by
  intro p h; exact (List.mem_append.mp h).elim (a p) (b p)

theorem empty (s : Slots) : Holds [] s := by simp [Holds]
theorem one (match_ : Matches k x) (seen : ∀ v, readArg s (.reg i) = .ok v → v = x) :
    Holds [(i,k)] s := by
  intro p hit v read
  cases List.mem_singleton.mp hit
  rw [seen v read]; exact match_

end Vive.Compiler.Optimization.Intervals
