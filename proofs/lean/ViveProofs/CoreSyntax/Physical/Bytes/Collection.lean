-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Declaration
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! The checked layout inventory preserves its source order and
    each declared name is unique across the linked inputs. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (Line ByteFields)
open Types (Each)
open Header (bind_iff)

def Authored (ln : Line) (layout : ByteFields) := ByteDeclaration ln.words layout
def distinctNames (x y : ByteFields) := x.name ≠ y.name

structure Collection (rows : List Line) (out : List ByteFields) : Prop where
  entries : Each Authored rows out
  names : (out.map ByteFields.name).Nodup

private theorem uniqueness (xs : List ByteFields) : (xs.map ByteFields.name).Nodup ↔ xs.Pairwise distinctNames := by
  change (xs.map ByteFields.name).Pairwise (· ≠ ·) ↔ _
  rw [List.pairwise_map]
  rfl

private theorem series_iff : Series Authored (fun _ => True) distinctNames rows out ↔ Collection rows out := by
  constructor
  · intro h; exact ⟨h.entries,(uniqueness _).mpr h.separate⟩
  · intro h; exact ⟨h.entries,by simp,(uniqueness _).mp h.names⟩

private theorem register : Series.Reader ByteFields.register Authored (fun _ => True) distinctNames := by
  intro prev ln out
  simp only [ByteFields.register,bind_iff,Linked.problem_iff,bytefields_iff,Series.Accept,
    Authored,distinctNames,and_assoc,true_and]
  apply exists_congr
  intro f
  by_cases seen : prev.any (·.name == f.name)
  · obtain ⟨g,m,eq⟩ := List.any_eq_true.mp seen
    simp [seen,throw,Functor.map,Except.map,bind,Except.bind]
    exact fun _ h => (h g m (eq_of_beq eq)).elim
  · have plain : ∀ g ∈ prev, g.name ≠ f.name := by
      simpa only [List.any_eq_false,beq_iff_eq] using Bool.eq_false_iff.mpr seen
    simp [seen,bind,Except.bind,pure,Except.pure,eq_comm]
    exact fun _ _ g mem => Ne.symm (plain g mem)

theorem collect_iff : ByteFields.collect rows = .ok out ↔ Collection rows out := by
  unfold ByteFields.collect
  simp only [bind_iff,Series.read_iff register,series_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,h,rfl⟩; exact h
  · intro h; exact ⟨out.reverse,by simpa using h,by simp⟩

theorem Collection.member (h : Collection rows out) :
    a ∈ out ↔ ∃ line ∈ rows, ByteDeclaration line.words a := by
  constructor
  · exact h.entries.right
  · rintro ⟨_,mem,decl⟩
    obtain ⟨b,m,known⟩ := h.entries.left mem
    cases Except.ok.inj (decl.read.symm.trans (ByteDeclaration.read known))
    exact m

theorem Collection.unique (h : Collection rows out)
    (one : x ∈ out) (two : y ∈ out) (same : x.name = y.name) : x = y := by
  have both : List.Pairwise distinctNames out := (uniqueness _).mp h.names
  clear h
  induction both with
  | nil => cases one
  | cons head _ ih =>
    rcases List.mem_cons.mp one with rfl | a <;> rcases List.mem_cons.mp two with rfl | b
    · rfl
    · exact (head _ b same).elim
    · exact (head _ a same.symm).elim
    · exact ih a b

end ViveProofs.CoreSyntax.Physical.Bytes
