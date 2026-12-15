-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Body

/-! A repeated immutable view input is copied into a dedicated
    live local with the same source and element layout. Selection takes the
    first such formal, and emitted local names reflect the number
    of locals already allocated at the source call. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot Ty)
open Vive.Frontend (parallelInputs)

def Matches (slot : Slot) (name : String) :=
  slot.name = name ∧ slot.live ∧ slot.ty.isView ∧ ¬slot.ty.isExclusiveView

def Shared (q : Proc) (seen : List String) (name : String) (i : Nat) :=
  name ∈ seen ∧ ∃ hi : i < q.args.length, Matches q.args[i] name ∧ ∀ j (h : j < i), ¬Matches q.args[j] name

def capture (p : Proc) (line : Line) (i n : Nat) : Slot :=
  {name:=s!"shared input {i} of parallel {p.body.size} at {n}",ty:=p.args[i]!.ty,live:=true,byteSource:=some (.input i),
   location:=some line.location}

inductive Copying (p : Proc) (line : Line) : List String → Nat → List String → List Slot → List String → Prop
  | nil : Copying p line seen n [] [] []
  | place (keep : ∀ i, ¬Shared p seen a i) (more : Copying p line (a::seen) n tail locals words) :
      Copying p line seen n (a::tail) locals (a::words)
  | share (found : Shared p seen a i) (more : Copying p line (a::seen) (n+1) tail locals words) :
      Copying p line seen n (a::tail) (capture p line i n :: locals) ((capture p line i n).name :: words)

private def lookup (q : Proc) (seen : List String) (name : String) :=
  if seen.contains name then q.args.findIdx? (fun s => s.name == name && s.sharedViewInput) else none

private theorem lookup_iff : lookup p seen a = some i ↔ Shared p seen a i := by
  by_cases before : a ∈ seen <;>
    simp [lookup,Shared,Matches,Slot.sharedViewInput,Ty.isSharedView,and_assoc,before,List.findIdx?_eq_some_iff_getElem,beq_iff_eq]

private theorem skipped : lookup p seen a = none ↔ ∀ i, ¬Shared p seen a i := by
  simp only [←lookup_iff]
  cases lookup p seen a <;> simp

theorem Copying.unique (h : Copying p ln seen n input fresh result) (k : Copying p ln seen n input extra tail) :
    fresh = extra ∧ result = tail := by
  induction h generalizing extra tail with
  | nil => cases k; exact ⟨rfl,rfl⟩
  | place no rest ih =>
    cases k with
    | share hit => exact (no _ hit).elim
    | place _ more => obtain ⟨rfl,rfl⟩ := ih more; exact ⟨rfl,rfl⟩
  | share hit rest ih =>
    cases k with
    | place no => exact (no _ hit).elim
    | share pick more =>
      cases Option.some.inj ((lookup_iff.mpr hit).symm.trans (lookup_iff.mpr pick))
      obtain ⟨rfl,rfl⟩ := ih more; exact ⟨rfl,rfl⟩

def appended (q : Proc) (slots : List Slot) := {q with locals:=q.locals++slots}

private theorem result (xs : List String) (seen n fresh words) :
    ∃ more ys, Copying p ln seen n xs more ys ∧
      parallelInputs.collect p ln seen n xs fresh words = (fresh.reverse ++ more,words.reverse ++ ys) := by
  induction xs generalizing seen n fresh words with
  | nil => exact ⟨[],[],.nil,by simp [parallelInputs.collect]⟩
  | cons x xs ih =>
    rw [parallelInputs.collect]
    cases which : lookup p seen x <;> unfold lookup at which <;> simp only [which]
    case none =>
      obtain ⟨slots,ys,plan,eq⟩ := ih (x::seen) n fresh (x::words)
      exact ⟨slots,x::ys,.place (skipped.mp which) plan,by simpa using eq⟩
    case some i =>
      let slot := capture p ln i n
      obtain ⟨slots,ys,plan,eq⟩ := ih (x::seen) (n+1) (slot::fresh) (slot.name::words)
      exact ⟨_,_,.share (lookup_iff.mp which) plan,by simpa [slot,capture] using eq⟩

def Inputs (p : Proc) (ln : Line) (seen input : List String) (q : Proc) (out : List String) :=
  ∃ slots, Copying p ln seen p.locals.length input slots out ∧ appended p slots = q

private theorem Copying.unshared (h : Copying p ln seen n xs slots ys) (plain : ¬p.args.any Slot.sharedViewInput) :
    slots = [] ∧ ys = xs := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | place _ _ ih => simp [ih]
  | share hit _ _ =>
    obtain ⟨_,hi,slot,_⟩ := hit
    apply False.elim
    apply plain
    exact List.any_eq_true.mpr ⟨_,List.getElem_mem hi,by simpa [Slot.sharedViewInput,Ty.isSharedView] using slot.2⟩

theorem inputs_iff : parallelInputs p seen xs ln = (q,ys) ↔ Inputs p ln seen xs q ys := by
  obtain ⟨slots,out,plan,eq⟩ := result (p:=p) (ln:=ln) xs seen p.locals.length [] []
  have made : parallelInputs p seen xs ln = (appended p slots,out) := by
    unfold parallelInputs
    split
    · rw [eq]
      cases slots <;> simp [appended]
    · rename_i plain
      simp [plan.unshared (fun hit => plain (by simp [hit])),appended]
  rw [made,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨slots,plan,rfl⟩
  · rintro ⟨other,read,rfl⟩
    obtain ⟨rfl,rfl⟩ := plan.unique read; exact ⟨rfl,rfl⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
