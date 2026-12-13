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

private abbrev State := MProd (Array String) (MProd Proc (List String))

private def step (p : Proc) (ln : Line) (name : String) (s : State) : Id (ForInStep State) :=
  let proc := s.2.1
  let seen := s.2.2
  match lookup p seen name with
  | some i =>
    let slot := capture p ln i proc.locals.length
    .yield ⟨s.1.push slot.name,appended proc [slot],name::seen⟩
  | _ => .yield ⟨s.1.push name,proc,name::seen⟩

private def run (p : Proc) (ln : Line) (s : State) (xs : List String) :=
  let out := (forIn xs s (step p ln)).run
  (out.2.1,out.1.toList)

private theorem result (xs : List String) (q : Proc) (seen words) :
    ∃ more ys, Copying p ln seen q.locals.length xs more ys ∧
      run p ln ⟨words,q,seen⟩ xs = (appended q more,words.toList ++ ys) := by
  induction xs generalizing q seen words with
  | nil => exact ⟨[],[],.nil,by simp [run,Id.run,appended]⟩
  | cons x xs ih =>
    unfold run
    rw [List.forIn_cons,step]
    cases which : lookup p seen x with
    | none =>
      obtain ⟨slots,ys,plan,eq⟩ := ih q (x::seen) (words.push x)
      exact ⟨slots,x::ys,.place (skipped.mp which) plan,by simpa [run] using eq⟩
    | some i =>
      let slot := capture p ln i q.locals.length
      obtain ⟨slots,ys,plan,eq⟩ := ih (appended q [slot]) (x::seen) (words.push slot.name)
      have size : (appended q [slot]).locals.length = q.locals.length+1 := by simp [appended]
      rw [size] at plan
      exact ⟨_,_,.share (lookup_iff.mp which) plan,by simpa [run,appended,slot] using eq⟩

def Inputs (p : Proc) (ln : Line) (seen input : List String) (q : Proc) (out : List String) :=
  ∃ slots, Copying p ln seen p.locals.length input slots out ∧ appended p slots = q

theorem inputs_iff : parallelInputs p seen xs ln = (q,ys) ↔ Inputs p ln seen xs q ys := by
  have shape : parallelInputs p seen xs ln = run p ln ⟨#[],p,seen⟩ xs := by
    simp only [parallelInputs,run,Id.run,Id.pure_eq,Id.bind_eq]
    rfl
  obtain ⟨slots,out,plan,eq⟩ := result (p:=p) (ln:=ln) xs p seen #[]
  rw [shape,eq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨slots,plan,rfl⟩
  · rintro ⟨other,read,rfl⟩
    obtain ⟨rfl,rfl⟩ := plan.unique read; exact ⟨rfl,rfl⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
