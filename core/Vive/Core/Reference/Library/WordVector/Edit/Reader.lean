-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Primitives
import Vive.Core.Reference.Library.Collection.Dense.Preflight

/-! Each index can be checked before an edit. A swap's outcome
    depends on both indices, even when the first test succeeds. -/
namespace Vive.Core.Reference.Library.WordVector.Edit
open Adapter Collection.Dense.Preflight Collection.Dense.Edit

private abbrev Pair := Ordering × Ordering
private def first (q : Operation) (r : Request) : UInt64 := if q.arity = 0 then 0 else r.first
private def bound (q : Operation) (r : Request) : Pair :=
  (position (first q r).toNat r.n,if q = .swap then position r.j r.n else .eq)
private def status (q : Operation) (b : Pair) : Bool :=
  match q with
  | .pop => b.1 != .eq
  | .release => true
  | .swap => b.1 == .lt && b.2 == .lt
  | _ => b.1 == .lt

private theorem outcome (q : Operation) (r : Request) : q.ok r = status q (bound q r) := by
  cases q <;> apply Bool.eq_iff_iff.mpr <;>
    simp [Operation.ok,status,bound,first,Operation.arity,same,earlier,Request.i,Request.j]
  rw [eq_comm (a:=0),Array.size_eq_zero_iff]

private def orders : List Ordering := [.lt,.eq,.gt]
private def tests (q : Operation) : List Pair :=
  if q=.swap then orders.flatMap (fun x => orders.map (x,·))
  else if q.arity=0 then [(.lt,.eq),(.eq,.eq)] else orders.map (·,.eq)
private abbrev Key q := {b : Pair // b ∈ tests q}

private def key (q : Operation) (r : Request) : Key q := ⟨bound q r,by
  unfold tests bound
  split
  · rename_i h
    simp only [h,↓reduceIte]
    cases position (first .swap r).toNat r.n <;> cases position r.j r.n <;> decide
  · split
    · rename_i empty
      have z : first q r = 0 := if_pos empty
      rw [z]
      by_cases vacant : r.n = 0
      · simp [position,vacant]
      · simp [position,Nat.pos_of_ne_zero vacant]
    · cases position (first q r).toNat r.n <;> decide⟩

private abbrev Source q form := Sample (fun r : q.Input form => key q r.toRequest)
private def scope (x : Source q form b) : Input q form (status q b.val) :=
  ⟨x.val,(outcome q x.val.toRequest).trans (congrArg (fun k => status q k.val) x.property)⟩
private abbrev frame (x : Source q form b) := env (scope x)
private theorem backing (x : Source q form b) :
    ∃ c xs, (frame x).object (.atom .original) = .buffer c xs ∧ (frame x).scalar .len = xs.size.toUInt64 :=
  ⟨_,_,rfl,rfl⟩

private def base (p : Checked) (q : Operation) (form : Bool) (b : Key q) : Reader (frame (form:=form) (q:=q) (b:=b)) p where
  primitive op f m := (primitive q form (status q b.val) op f m).map fun d =>
    ⟨d.ok,d.out,d.final,fun x => d.sound (scope x)⟩
  calculate f a l := match f,a,l with
    | .sub,.ref .len,.lit n =>
      if h : q = .swapRemove ∧ (status q b.val) ∧ n=1 then
        some ⟨.ref .last,fun x => by
          obtain ⟨rfl,yes,rfl⟩ := h
          have hit : x.val.first.toNat < x.val.items.size := of_decide_eq_true ((scope x).property.trans yes)
          exact (UInt64.ofNat_sub (show 1 ≤ x.val.items.size by omega)).symm⟩
      else none
    | _,_,_ => none

private def reader (p : Checked) (q : Operation) (form : Bool) (b : Key q) : Reader (frame (form:=form) (q:=q) (b:=b)) p :=
  let left := if q.arity = 0 then .lit 0 else .ref .first
  let primary := observe (base p q form b) (.atom .original) left .len b.val.1 backing (by
    intro x
    have n : (frame x).number left = first q x.val.toRequest := by unfold left first;split <;> rfl
    rw [n]
    change position _ x.val.items.size.toUInt64.toNat = _
    rw [UInt64.toNat_ofNat_of_lt' x.val.toRequest.fits]
    exact congrArg (fun k => k.val.1) x.property)
  if two : q = .swap then observe primary (.atom .original) (.ref .second) .len b.val.2 backing (by
    intro x
    change position x.val.second.toNat x.val.items.size.toUInt64.toNat = _
    rw [UInt64.toNat_ofNat_of_lt' x.val.toRequest.fits]
    have second := congrArg (fun k => k.val.2) x.property
    simpa only [key,bound,two,↓reduceIte] using second)
  else primary

private def cases_ (p : Checked) (q : Operation) (form : Bool) : Cases (q.spec form) (Key q) Mark Cell p where
  all := (tests q).attach
  covers := by intro k;exact List.mem_attach _ _
  classify r := key q r.toRequest
  world _ := frame
  pattern b := pattern q form (status q b.val)
  meaning _ x := meaning q form _ (scope x)
  reader := reader p q form

def certify? (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  (q.signature proc).attach.findSome? fun ⟨form,h⟩ =>
    let raw := cases_ p q form.scalar
    let read (displaces : Bool) : Option (Implementation
        ((if displaces then form.format.returned else Call.tagged) ∘ q.spec form.scalar) p proc) :=
      match displaces with
      | true => form.format.read? raw (fun _ _ => ⟨_,rfl⟩) proc
      | false => raw.tagged? proc
    (read q.displaces).map (Certificate.mk form h)

def direct? (q : Operation) (words : Bool) (p : Checked) (proc : CheckedProc) :
    Option (Implementation (q.spec words) p proc) :=
  (cases_ p q words).certify? proc

end Vive.Core.Reference.Library.WordVector.Edit
