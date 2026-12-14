-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Filter.Model

/-! The in-progress bucket and all higher buckets partition the
    remaining visits. Taking a key cannot change their order. -/
namespace Vive.Core.Reference.Library.WordSet.Filter
variable {K : Type} [Key K]

def later (t : Table K) (b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => t.path (some b)++later t (b+1) n

theorem among (t : Table K) (b n : Nat) :
    i∈later t b n ↔ ∃ k, b≤k ∧ k<b+n ∧ i∈t.path (some k) := by
  induction n generalizing b with
  | zero => simp [later];omega
  | succ n ih =>
    rw [later,List.mem_append,ih]
    constructor
    · rintro (here | ⟨k,lo,hi,key⟩)
      · exact ⟨b,by omega,by omega,here⟩
      · exact ⟨k,by omega,by omega,key⟩
    · rintro ⟨k,lo,hi,key⟩
      by_cases eq : k=b
      · exact .inl (eq ▸ key)
      · exact .inr ⟨k,by omega,by omega,key⟩

theorem distinct {t : Table K} (v : t.Valid) (b n : Nat) : (later t b n).Nodup := by
  induction n generalizing b with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.pairwise_append.mpr ⟨v.paths.unique _,ih _,?_⟩
    intro i here j tail eq
    obtain ⟨k,lo,_,key⟩ := (among ..).mp tail
    exact v.paths.separate (by simp;omega) _ here (eq ▸ key)

namespace Cursor
def pending (x : Cursor K) := x.rest++later x.t (x.bin+1) (dirs x.t.cap-(x.bin+1))
theorem opened (x : Cursor K) (b le) :
    (x.atBin b le).pending=later x.t b (dirs x.t.cap-b) := by
  change x.t.path (some b)++later x.t (b+1) (dirs x.t.cap-(b+1))=_
  by_cases e : b=dirs x.t.cap
  · have no : x.t.path (some b)=[] := (x.atBin b le).exhausted e
    simp [no,show dirs x.t.cap-b=0 by omega,show dirs x.t.cap-(b+1)=0 by omega,later]
  · rw [show dirs x.t.cap-b=(dirs x.t.cap-(b+1))+1 by omega,later]

theorem initial (x : Cursor K) :
    x.begin_.pending.Nodup ∧ (i∈x.begin_.pending ↔ ∃ k, x.t.slots[i]?=some (some k)) := by
  unfold begin_
  rw [opened]
  refine ⟨distinct x.valid ..,?_⟩
  rw [among]
  constructor
  · rintro ⟨_,_,_,k⟩
    exact ⟨_,x.valid.stored k⟩
  · rintro ⟨k,h⟩
    have item : k∈x.t.items := (resident _).mpr ⟨i,h⟩
    have ne : x.t.len≠0 := Nat.ne_of_gt (List.length_pos_of_mem item)
    have e := (x.valid.located h).1
    rw [if_neg ne,Nat.sub_zero,Nat.zero_add]
    exact ⟨_,Nat.zero_le _,active x.valid e,e⟩

def advance (x : Cursor K) (h : x.bin<dirs x.t.cap) := x.atBin (x.bin+1) h
def skip (x : Cursor K) := x.bin<dirs x.t.cap ∧ x.rest=[]
instance (x : Cursor K) : Decidable x.skip := inferInstanceAs (Decidable (_∧_))
def seek (x : Cursor K) : Cursor K := if h : x.skip then seek (x.advance h.1) else x
termination_by dirs x.t.cap-x.bin
decreasing_by have:=(show x.skip by assumption).1;simp only [advance,atBin];omega

theorem sought (x : Cursor K) :
    x.seek.t=x.t ∧ x.bin≤x.seek.bin ∧ x.seek.pending=x.pending ∧ ¬x.seek.skip := by
  rw [seek]
  split
  · rename_i h
    obtain ⟨t,lo,keep,stop⟩ := sought (x.advance h.1)
    refine ⟨t,Nat.le_trans (Nat.le_succ _) lo,?_,stop⟩
    rw [keep,advance,opened,pending,h.2,List.nil_append]
  · exact ⟨rfl,Nat.le_refl _,rfl,by assumption⟩
termination_by dirs x.t.cap-x.bin
decreasing_by have:=(show x.skip by assumption).1;simp only [advance,atBin];omega

theorem missed (x : Cursor K) (no : x.seek.rest=[]) :
    x.seek.bin=dirs x.t.cap ∧ x.pending=[] := by
  obtain ⟨t,_,pending_,stop⟩ := x.sought
  have bound := x.seek.bound
  have end_ : x.seek.bin=dirs x.seek.t.cap := by
    unfold skip at stop
    have : ¬x.seek.bin<dirs x.seek.t.cap := fun lt => stop ⟨lt,no⟩
    omega
  refine ⟨by rw [end_,t],?_⟩
  rw [←pending_,pending,no,end_,show dirs x.seek.t.cap-(dirs x.seek.t.cap+1)=0 by omega]
  rfl
end Cursor

namespace Probe
private theorem higher (v : Probe K) (n) (lt : v.val.bin<b) :
    later v.take.t b n=later v.val.t b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [later,later,ih (by omega)]
    simp [take,Table.path,Table.recycle,Forest.recycle,Forest.insert,Forest.remove,Forest.update,Nat.ne_of_gt lt]
theorem decisions (v : Probe K) :
    v.val.pending=v.val.index::v.keep.pending ∧ v.take.pending=v.keep.pending := by
  constructor
  · unfold Cursor.pending
    rw [Cursor.more v.property]
    rfl
  · change v.val.rest.tail ++ later v.take.t (v.val.bin+1) (dirs v.val.t.cap-(v.val.bin+1))=_
    rw [higher v _ (Nat.lt_succ_self _)];rfl
end Probe
end Vive.Core.Reference.Library.WordSet.Filter
