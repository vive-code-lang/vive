-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Inputs
import Std.Data.HashMap.Lemmas

/-! Named live inputs, owner aliases and copied word references. -/
namespace ViveProofs.Surface.ProviderInputs
open Vive.Surface.Provider

abbrev Table := Std.HashMap String (Formal × Nat)

def Live (fs : Array Formal) (i : Nat) (f : Formal) := fs[i]? = some f ∧ f.entry

def Unique (fs : Array Formal) :=
  ∀ i j f g, Live fs i f → Live fs j g → f.name = g.name → i = j

private def add (m : Table) (row : Formal × Nat) :=
  if row.1.entry then m.insert row.1.name row else m

theorem indexed (hit : (Inputs.of fs).live[name]? = some (f,i)) : Live fs i f ∧ f.name = name := by
  let sound := fun (m : Table) => m[name]? = some (f,i) → Live fs i f ∧ f.name = name
  suffices sound (fs.zipIdx.foldl add {}) from this hit
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := sound)
  · simp [sound]
  rintro m old ⟨g,j⟩ seen at_
  simp only [add] at at_
  split at at_
  · rename_i entry
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at at_
    split at at_
    · cases Option.some.inj at_
      obtain ⟨_,bound,eq⟩ := Array.mem_zipIdx (Array.mem_toList.mp seen)
      exact ⟨⟨by simp [eq,show i < fs.size by simpa using bound],entry⟩,by assumption⟩
    · exact old at_
  · exact old at_

private theorem contains (rows : List (Formal × Nat)) (m : Table) (k : String) :
    k ∈ rows.foldl add m ↔ k ∈ m ∨ ∃ row ∈ rows, row.1.entry ∧ row.1.name = k := by
  induction rows generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases entry : x.1.entry <;> simp [add,entry,Std.HashMap.mem_insert,or_assoc,or_left_comm]

theorem lookup (names : Unique fs) (h : Live fs i f) : (Inputs.of fs).live[f.name]? = some (f,i) := by
  have shown : f.name ∈ (Inputs.of fs).live := by
    change f.name ∈ fs.zipIdx.foldl add {}
    rw [←Array.foldl_toList,contains]
    have pair : (fs.zipIdx)[i]? = some (f,i) := by simp [Array.getElem?_zipIdx,h.1]
    exact .inr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? pair),h.2,rfl⟩
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?] at shown
  obtain ⟨⟨g,j⟩,found⟩ := Option.isSome_iff_exists.mp shown
  obtain ⟨more,eq⟩ := indexed found
  have := names j i g f more h eq
  subst j
  cases Option.some.inj (more.1.symm.trans h.1)
  exact found

private def eligible (fs : Array Formal) (ty : Vive.Core.Ty) (row : Formal × Nat) :=
  Live fs row.2 row.1 ∧ row.1.ty = ty

private def exactName (fs : Array Formal) (name : String) (ty : Vive.Core.Ty) :=
  (Inputs.of fs).live[name]?.filter (·.1.ty == ty)

private theorem exact_name (unique : Unique fs) (row : Formal × Nat) :
    exactName fs name ty = some row ↔ eligible fs ty row ∧ row.1.name = name := by
  rw [exactName,Option.filter_eq_some]
  obtain ⟨f,i⟩ := row
  constructor
  · rintro ⟨found,kind⟩
    obtain ⟨live,key⟩ := indexed found
    exact ⟨⟨live,beq_iff_eq.mp kind⟩,key⟩
  · rintro ⟨⟨live,kind⟩,rfl⟩
    exact ⟨lookup unique live,beq_iff_eq.mpr kind⟩

theorem word_reference_iff (unique : Unique fs) :
    (Inputs.of fs).wordReference? name = some (f,i) ↔ Live fs i f ∧ f.ty = .ref .word ∧ f.name = name := by
  rw [←and_assoc]
  exact exact_name unique (f,i)

private def compatible (fs : Array Formal) (ty : Vive.Core.Ty) :=
  fs.zipIdx.filter fun (f,_) => f.entry && f.ty == ty

private theorem selected (r : Formal × Nat) : r ∈ compatible fs ty ↔ eligible fs ty r := by
  obtain ⟨f,i⟩ := r
  simp only [compatible,Array.mem_filter,Bool.and_eq_true,beq_iff_eq,eligible,Live,and_assoc]
  constructor
  · rintro ⟨at_,rest⟩
    obtain ⟨_,bound,eq⟩ := Array.mem_zipIdx at_
    exact ⟨by simp [eq,show i < fs.size by simpa using bound],rest⟩
  · rintro ⟨at_,rest⟩
    exact ⟨Array.mem_of_getElem? (i := i) (by simp [Array.getElem?_zipIdx,at_]),rest⟩

private theorem positions (fs : List Formal) (i : Nat) : (fs.zipIdx i).Nodup := by
  induction fs generalizing i with
  | nil => simp
  | cons f fs ih =>
    rw [List.zipIdx_cons,List.nodup_cons]
    exact ⟨fun seen => by have := (List.mem_zipIdx seen).1; omega,ih _⟩

private theorem singleton (valid : eligible fs ty row) (only : ∀ other, eligible fs ty other → other = row) :
    compatible fs ty = #[row] := by
  let choices := (compatible fs ty).toList
  have distinct : choices.Nodup := by
    unfold choices compatible
    rw [Array.toList_filter,Array.toList_zipIdx]
    exact List.Pairwise.filter _ (positions _ _)
  have present : row ∈ choices := Array.mem_toList.mpr ((selected _).mpr valid)
  have members : ∀ x ∈ choices, x = row := fun x h => only x ((selected _).mp (Array.mem_toList.mp h))
  apply Array.toList_inj.mp
  change choices = [row]
  cases pick : choices with
  | nil => simp [pick] at present
  | cons x xs =>
    have a := members x (by simp [pick])
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have b := members y (by simp [pick])
      simp [pick,b] at distinct

/-- A different Source name can select an owner only if the full physical
    carrier, including its type arguments, determines a unique live slot. -/
def Owner (fs : Array Formal) (name : String) (ty : Vive.Core.Ty) (f : Formal) (i : Nat) :=
  Live fs i f ∧ f.ty = ty ∧ (f.name = name ∨ ∀ j g, Live fs j g → g.ty = ty → j = i)

theorem owner_iff (unique : Unique fs) :
    (Inputs.of fs).owner target name ty = .ok (f,i) ↔ Owner fs name ty f i := by
  unfold Inputs.owner
  rw [←exactName]
  cases found : exactName fs name ty with
  | some row =>
    obtain ⟨g,j⟩ := row
    obtain ⟨⟨live,kind⟩,named⟩ := (exact_name unique _).mp found
    constructor
    · intro eq
      cases Except.ok.inj eq
      exact ⟨live,kind,.inl named⟩
    · rintro ⟨valid,_,allowed⟩
      have pos := allowed.elim (fun eq => unique j i g f live valid (named.trans eq.symm))
        (fun one => one _ _ live kind)
      subst j
      cases Option.some.inj (live.1.symm.trans valid.1)
      rfl
  | none =>
    dsimp only [bind,Except.bind,pure,Except.pure,Inputs.of]
    rw [←compatible]
    constructor
    · intro eq
      have only : compatible fs ty = #[(f,i)] := by
        generalize compatible fs ty = choices at eq ⊢
        obtain ⟨left⟩ := choices
        cases left with
        | nil => contradiction
        | cons row tail =>
          cases tail with
          | nil => cases Except.ok.inj eq; rfl
          | cons => contradiction
      obtain ⟨live,kind⟩ := (selected (fs:=fs) (ty:=ty) (f,i)).mp (by simp [only])
      refine ⟨live,kind,.inr ?_⟩
      intro j g valid ok
      have mem := (selected (g,j)).mpr ⟨valid,ok⟩
      have pair : (g,j) = (f,i) := by simpa [only] using mem
      exact (Prod.mk.inj pair).2
    · rintro ⟨valid,kind,named | alone⟩
      · have hit := (exact_name unique (f,i)).mpr ⟨⟨valid,kind⟩,named⟩
        rw [found] at hit
        contradiction
      · have only : compatible fs ty = #[(f,i)] := singleton ⟨valid,kind⟩ (by
          rintro ⟨g,j⟩ ⟨live,ok⟩
          have := alone j g live ok
          subst j
          exact Prod.ext (Option.some.inj (live.1.symm.trans valid.1)) rfl)
        rw [only]
        rfl

end ViveProofs.Surface.ProviderInputs
