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

theorem eachM {xs : List α} {f : α → Result Unit} {u : Unit} (h : xs.forM f = .ok u) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = .ok u at h
    obtain ⟨_,head,tail⟩ := bind_ok h
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

private theorem taken {u : Unit}
    (h : (requireState d s i true >>= fun _ => if SlotState.hasLoan s i then throw e else pure ()) = .ok u) :
    Present s i true ∧ Free s i := by
  obtain ⟨_,present,free⟩ := bind_ok h
  exact ⟨required present,unheld free⟩

private theorem written {u : Unit}
    (h : ((if SlotState.hasLoan s i then throw e else pure ()) >>= fun _ => newValue c.decl c.slot s i) = .ok u) :
    Free s i ∧ Fresh c s i := by
  obtain ⟨_,free,present⟩ := bind_ok h
  exact ⟨unheld free,writable present⟩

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
  unfold grouped at one
  split at one <;> try contradiction
  case' h_5 _ _ _ borrow => cases borrow
  all_goals
    dsimp only [transfer] at ran
    simp only [Unpartitioned] at plain
    try simp only [plain,Bool.false_eq_true,if_false] at ran
    obtain ⟨_,action,_⟩ := bind_ok ran
    obtain ⟨_,head,more⟩ := bind_ok action
    obtain ⟨_,parts,_⟩ := bind_ok more
    have fields := eachM parts
  case h_1 =>
    apply words (show True ∧ _ from ⟨trivial,written head⟩)
    exact fun _ h => word (fields _ h)
  all_goals
    apply slots
    · refine ⟨trivial,?_⟩
      first | exact taken head | exact written head | exact required head | exact taken (original head)
    intro i hit
    first | exact taken (fields i hit) | exact written (fields i hit)

theorem grouped_queries (one : grouped op) (flat : Unplaced c) (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out) :
    Queries c s op := by
  apply grouped_unpartitioned one _ ran
  unfold Unpartitioned
  split <;> first | exact flat.partition _ _ | trivial

private theorem product (roots : Typing.Plain.Unbound g) : Typing.Product g f d fields pack := by
  unfold Typing.Product
  rw [roots]
  simp

theorem grouped_duties (roots : Typing.Plain.Unbound g) (one : grouped op) : Obligations g s op := by
  unfold grouped at one
  split at one <;> try contradiction
  case' h_5 _ _ _ borrow => cases borrow
  all_goals simp only [Obligations]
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
  simp only [standard,Bool.or_eq_true] at one
  rcases one with (prim | group_) | end_
  · exact reads h prim roots reuse width ty types guards apart
  · have restore : Typing.restoresOctets op = false := by
      unfold grouped at group_
      split at group_ <;> first | contradiction | rfl
    exact checked_reads h (grouped_queries group_ flat h) (grouped_duties roots group_) restore (.empty roots) reuse width ty types guards apart
  split at end_ <;> first | contradiction | exact end_reads h apart

end Vive.Core.Check.Flow.AccessFacts
