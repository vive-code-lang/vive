-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Buckets

/-! Each populated row in an unfinished document comes from lexing its original fragment independently. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lexFrame)

def Fragment (path text : String) (i : Nat) (ts : Array Token) :=
  ts = #[] ∨ ∃ line items, (text.splitOn "\n")[i]? = some line ∧ lexFrame path line (i+1) = .ok items ∧ ts = items.pop

private def Filled (path text : String) (groups : Buckets) := ∀ i, Fragment path text i (groups[i]?.getD #[])

private theorem blank (size : Nat) : Filled path text (Array.replicate size #[]) := by
  intro i
  left
  simp only [Array.getElem?_replicate]
  split <;> rfl

private theorem place (h : Filled path text groups) (row : Fragment path text n ts) : Filled path text (groups.set! n ts) := by
  intro i
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split
  · split
    · subst i; exact row
    · exact .inl rfl
  · exact h i

private def row (path : String) (pair : String × Nat) (bins : Buckets) : Id (ForInStep Buckets) :=
  if let .ok ts := lexFrame path pair.1 (pair.2+1) then pure (.yield (bins.set! pair.2 ts.pop)) else pure (.yield bins)

private theorem fill (rows : List (String × Nat)) (seen : ∀ p ∈ rows, (text.splitOn "\n")[p.2]? = some p.1)
    (h : Filled path text bins) : Filled path text (Id.run (forIn rows bins (row path))) := by
  induction rows generalizing bins with
  | nil => exact h
  | cons p ps ih =>
    have known := seen p List.mem_cons_self
    have rest : ∀ z ∈ ps, (text.splitOn "\n")[z.2]? = some z.1 := fun t m => seen t (List.mem_cons_of_mem _ m)
    rw [List.forIn_cons]
    cases ok : lexFrame path p.fst (p.snd+1) with
    | error => simp only [row,ok,pure_bind];exact ih rest h
    | ok ts =>
      simp only [row,ok,pure_bind]
      exact ih rest (place h (.inr ⟨_,_,known,ok,rfl⟩))

private theorem rows (bad : lexFrame path text 1 = .error why) :
    (Document.parse path text).rows = Id.run (forIn (text.splitOn "\n").zipIdx (initial (Document.parse path text)) (row path)) := by
  simp only [Document.parse,Document.ofMap,mapSource,bad,initial,Id.run,bind,pure,Id.instMonad]
  rfl

theorem fragment (bad : lexFrame path text 1 = .error why) (n : Nat) :
    Fragment path text (n-1) ((Document.parse path text).row n) := by
  unfold Document.row
  rw [rows bad]
  exact fill (text.splitOn "\n").zipIdx (by
    rintro ⟨line,i⟩ mem
    exact List.mem_zipIdx_iff_getElem?.mp mem)
    (blank _) (n-1)

end Position

end ViveProofs.Diagnostics.Editor
