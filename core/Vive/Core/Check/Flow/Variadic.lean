-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.EndReads

/-! Source checks for products and variable-length argument lists.
    With distinct field homes, packing consumes every field and
    opening the product supplies a fresh destination for each one. -/
namespace Vive.Core.Check.Flow.AccessFacts
open Result
open Typing (Obligations)

def Unplaced (c : TransferScope) := ∀ i, (c.slot i).placeHome = none

theorem Unplaced.partition (h : Unplaced c) (dst : Nat) (args : List Nat) : Check.partition c.slot dst args = false := by
  unfold Check.partition
  cases args
  · rfl
  rename_i x xs
  simp [h x]

private theorem slots {init : Prop} {xs : List Nat} (first : init) (all : ∀ i ∈ xs, Query c s role i) :
    ((xs.mapM (slot c s role)).run init).2 := many _ (fun _ hv _ h => ⟨h,all _ hv⟩) first

private theorem words {init : Prop} {xs : List Arg} (first : init) (all : ∀ w ∈ xs, Word s w) :
    ((xs.mapM (arg s)).run init).2 := many _ (fun _ hv _ h => ⟨h,all _ hv⟩) first

def grouped : Op → Bool
  | .fromWords .. | .pack .. | .unpack .. | .inject .. | .caseOf .. => true
  | _ => false

def Unpartitioned (c : TransferScope) : Op → Prop
  | .pack dst ids | .unpack dst ids => partition c.slot dst ids = false
  | _ => True

private theorem original {k : Unit → Result Unit} (h : (readOpening d s i >>= k) = .ok u) :
    (requireState d s i true >>= k) = .ok u := by
  obtain ⟨_,read,next⟩ := Result.bind_ok h
  rw [readOpening_source read]
  exact next

theorem grouped_unpartitioned (one : grouped op) (plain : Unpartitioned c op) (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out) :
    Queries c s op := by
  cases op <;> try contradiction
  case' caseOf _ _ _ borrow => cases borrow
  all_goals
    dsimp only [transfer] at ran
    dsimp only [Unpartitioned] at plain
    try simp only [plain,Bool.false_eq_true,if_false] at ran
    obtain ⟨_,action,_⟩ := bind_ok ran
    obtain ⟨_,head,more⟩ := bind_ok action
    obtain ⟨_,parts,_⟩ := bind_ok more
    have fields := Result.forM_ok_iff.mp parts
  case fromWords =>
    exact words ⟨trivial,fresh head⟩ fun _ h => word (fields _ h)
  case pack | inject =>
    exact slots ⟨trivial,fresh head⟩ fun _ h => exclusive (fields _ h)
  case unpack | caseOf.false =>
    exact slots ⟨trivial,exclusive (original head)⟩ fun _ h => fresh (fields _ h)
  case caseOf.true =>
    exact slots ⟨trivial,required head⟩ fun _ h => fresh (fields _ h)

theorem grouped_queries (one : grouped op) (flat : Unplaced c) (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out) :
    Queries c s op := by
  apply grouped_unpartitioned one _ ran
  cases op <;> first | exact True.intro | exact flat.partition _ _

private theorem product (roots : Typing.Plain.Unbound g) : Typing.Product g f d fields pack := by
  unfold Typing.Product
  rw [roots]
  simp

theorem grouped_duties (roots : Typing.Plain.Unbound g) (one : grouped op) : Obligations g s op := by
  cases op <;> try contradiction
  case' caseOf _ _ _ borrow => cases borrow
  all_goals dsimp only [Obligations]
  all_goals try exact product roots
  all_goals
    refine ⟨product roots,fun _ => .inr ?_⟩
    rw [roots]
    simp

def standard (op : Op) := simple op || grouped op || (op matches .endLoans ..)

theorem standard_reads (h : transfer c pc (SlotState.hasLoan s) s op = .ok out) (one : standard op)
    (flat : Unplaced c) (roots : Typing.Plain.Unbound g) (reuse : Reuse c g) (width : s.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : Typing.HasOperands g op) (guards : Guarded g op)
    (apart : Typing.Separates g s op) : Typing.Reads g s op := by
  dsimp only [standard] at one
  simp only [Bool.or_eq_true] at one
  rcases one with (prim | group_) | end_
  · exact reads h prim roots reuse width ty types guards apart
  · have restore : Typing.restoresOctets op = false := by
      cases op <;> first | rfl | contradiction
    exact checked_reads h (grouped_queries group_ flat h) (grouped_duties roots group_) restore (.empty roots) reuse width ty types guards apart
  cases op <;> try contradiction
  exact end_reads h apart

end Vive.Core.Check.Flow.AccessFacts
