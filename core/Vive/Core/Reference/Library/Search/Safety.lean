-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Probe

/-! Every visited interval is inside the encoded extent. Once the loop
    begins the interval is nonempty. Each midpoint lies in that
    interval regardless of the ordering of the supplied elements. -/
namespace Vive.Core.Reference.Library.Search

namespace Probe
open IR

private theorem half (w : UInt64) : (Bin.shr.eval w 1).toNat = w.toNat / 2 := by
  simp [Bin.eval,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]

private theorem bounded_add (u v : UInt64) : (Bin.add.eval u v).toNat ≤ u.toNat + v.toNat := by
  rw [Bin.eval,UInt64.toNat_add]
  exact Nat.mod_le _ _

private theorem decrement (u v : UInt64) (h : v.toNat < u.toNat) : (Bin.sub.eval u v).toNat = u.toNat-v.toNat := by
  exact UInt64.toNat_sub_of_le u v (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))

abbrev count (s : Slots) := (extent s 0).toNat
abbrev pos (s : Slots) := (read s (.reg 3)).toNat
abbrev width (s : Slots) := (read s (.reg 5)).toNat
abbrev room (l : Scratch) (s : Slots) := (read s (.reg l.half)).toNat
abbrev mid (l : Scratch) (s : Slots) := (read s (.reg l.mid)).toNat

def within (s : Slots) := pos s + width s ≤ count s
def active (s : Slots) := within s ∧ 0 < width s
def splitAt (l : Scratch) (s : Slots) := within s ∧ room l s < width s
def probe (l : Scratch) (s : Slots) := splitAt l s ∧ mid l s ≤ pos s + room l s

def invariant (l : Scratch) (pc : Nat) (s : Slots) :=
  match pc with
  | 0 => True
  | 1 => pos s = 0
  | 2 => within s
  | 3 | 4 | 10 => active s
  | 5 => splitAt l s
  | 6 | 7 | 8 => probe l s
  | 9 => pos s + width s ≤ count s + room l s ∧ room l s < width s
  | 11 => pos s < count s
  | 12 | 13 | 14 | 15 => True
  | _ => False

private theorem next (layout : l.permutation) (size : max l.half l.mid < s.size) (h : invariant l pc s) (ran : transition l pc s dst t) : invariant l dst t := by
  have fresh : 5 < l.half ∧ 5 < l.mid ∧ 5 < l.value ∧
      l.half ≠ l.mid ∧ l.half ≠ l.value ∧ l.mid ≠ l.value := by
    rcases layout with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have a : 3 < s.size := by omega
  have b : 5 < s.size := by omega
  have c : l.half < s.size := by omega
  have d : l.mid < s.size := by omega
  match pc with
  | 0 =>
    rcases ran with ⟨rfl,rfl⟩
    simp (disch:=omega) [invariant,pos,a]
  | 1 =>
    rcases ran with ⟨rfl,rfl⟩
    simp (disch:=omega) [invariant,within,pos,width,count,b] at *
    omega
  | 2 =>
    rcases ran with ⟨rfl,rfl⟩
    split
    · exact True.intro
    · refine ⟨h,?_⟩
      rename_i neq
      simp [Cmp.eval,←UInt64.toNat_inj] at neq
      unfold width
      omega
  | 3 =>
    rcases ran with ⟨rfl,rfl⟩
    split
    · exact h
    · change active t at h
      change pos t < count t
      unfold active within at h
      omega
  | 4 =>
    rcases ran with ⟨rfl,rfl⟩
    simp (disch:=omega) [invariant,active,splitAt,within,pos,width,room,count,c,half] at *
    omega
  | 5 =>
    rcases ran with ⟨rfl,rfl⟩
    simp (disch:=omega) [invariant,probe,splitAt,within,mid,pos,width,room,count,d,bounded_add] at *
    exact h
  | 6 =>
    rcases ran with ⟨rfl,_,rfl⟩|⟨rfl,fail⟩
    · simpa (disch:=omega) [invariant,probe,splitAt,within,mid,pos,width,room,count] using h
    · change probe l s at h
      change count s ≤ mid l s at fail
      unfold probe splitAt within at h
      omega
  | 7 =>
    rcases ran with ⟨rfl,rfl⟩
    simpa (disch:=omega) [invariant,probe,splitAt,within,mid,pos,width,room,count] using h
  | 8 =>
    rcases ran with ⟨rfl,rfl⟩
    simp (disch:=omega) [invariant,probe,splitAt,within,mid,pos,width,room,count,a] at *
    split <;> omega
  | 9 =>
    rcases ran with ⟨rfl,rfl⟩
    have e := decrement _ _ h.2
    simp (disch:=omega) [invariant,active,within,pos,width,room,count,b,e] at *
    omega
  | 10 => rcases ran with ⟨rfl,rfl⟩; exact h
  | 11 =>
    rcases ran with ⟨rfl,_,rfl⟩|⟨rfl,fail⟩
    · exact True.intro
    · exact (Nat.not_le.mpr h fail).elim
  | 12 => rcases ran with ⟨rfl,rfl⟩; exact True.intro
  | 13 => rcases ran with ⟨rfl,rfl⟩; exact True.intro
  | 14 => rcases ran with ⟨rfl,rfl⟩; exact True.intro
  | 15 => cases ran
  | _+16 => cases h

theorem holds (k : Kernel proc l) (size : max l.half l.mid < initial.size) (h : Analysis.Visit (RawStep proc policy) initial pc s) :
    invariant l pc s := by
  induction h with
  | entry => exact True.intro
  | next path edge ih => exact next k.layout (by rw [RawStep.size path]; exact size) ih (move k edge)

end Probe

/-- Both search loads address an element of the supplied span. The
    declaration's key, limit and source contents are arbitrary. -/
theorem Kernel.probe_in_range (k : Kernel proc l) (size : max l.half l.mid < initial.size)
    (seen : Analysis.Visit (RawStep proc policy) initial pc s)
    (site : pc = 6 ∨ pc = 11) (data_ : readWords s 0 = .ok xs)
    (word : readArg s (.reg (if pc = 6 then l.mid else 3)) = .ok i) : i.toNat < xs.size := by
  have inv := Probe.holds k size seen
  have bound : Probe.count s ≤ xs.size := by
    simp only [Probe.count,Probe.extent,readLength_of_readWords data_,Except.toOption,Option.getD_some]
    exact Nat.mod_le _ _
  rcases site with rfl|rfl
  · have lt : Probe.mid l s < Probe.count s := by
      change Probe.probe l s at inv
      unfold Probe.probe Probe.splitAt Probe.within at inv
      omega
    simp at word
    simpa [Probe.mid,Probe.read,word,Except.toOption] using Nat.lt_of_lt_of_le lt bound
  · change Probe.pos s < Probe.count s at inv
    simp at word
    simpa [Probe.pos,Probe.read,word,Except.toOption] using Nat.lt_of_lt_of_le inv bound

theorem Kernel.no_fault (k : Kernel proc l) (size : max l.half l.mid < initial.size) (h : Analysis.Visit (RawStep proc policy) initial pc s) :
    proc.code[pc]? ≠ some .fault := by
  have before : pc < 16 := by
    by_cases small : pc < 16
    · exact small
    obtain ⟨n,rfl⟩ : ∃ n, pc = n+16 := ⟨pc-16,by omega⟩
    exact (Probe.holds k size h).elim
  have test : ∀ i : Fin 16, ((Kernel.code l)[i.val]? matches some .fault) = false := by
    rcases k.layout with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro bad
  specialize test ⟨pc,before⟩
  rw [←k.site,bad] at test
  cases test

end Vive.Core.Reference.Library.Search
