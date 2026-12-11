-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider
import ViveProofs.Except
import ViveProofs.Surface.ProviderInputs.Selection

/-! Binding maps the ordered, resolved arguments to exactly the live Core
    inputs. No output, duplicate input or unbound live formal is permitted. -/
namespace ViveProofs.Surface.ProviderInputs
open Vive.Surface.Provider

abbrev Arg := String × Vive.Core.Ty
private abbrev Row := Arg × Nat
private def fits (m : Table) (r : Row) := ∃ f, m[r.1.1]? = some (f,r.2) ∧ r.1.2 = f.ty

private theorem same (left : fits m x) (right : fits m y) (names : x.1.1 = y.1.1) : x = y := by
  obtain ⟨f,read,type⟩ := left
  obtain ⟨g,other,kind⟩ := right
  rw [names,other] at read
  obtain ⟨rfl,pos⟩ := Prod.mk.inj (Option.some.inj read)
  exact Prod.ext (Prod.ext names (type.trans kind.symm)) pos.symm

private theorem erased (m : Table) (k : String) (r : Row) :
    fits (m.erase k) r ↔ k ≠ r.1.1 ∧ fits m r := by
  by_cases eq : k = r.1.1 <;> simp [fits,Std.HashMap.getElem?_erase,eq]

private def exactRows (m : Table) (rows : List Row) :=
  (rows.map (·.1.1)).Nodup ∧ ∀ r, r ∈ rows ↔ fits m r

private theorem empty_rows (m : Table) : exactRows m [] ↔ m.isEmpty := by
  simp only [exactRows,List.map_nil,List.nodup_nil,true_and,List.not_mem_nil,false_iff,
    Std.HashMap.isEmpty_iff_forall_not_mem,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
  constructor
  · intro h k present
    obtain ⟨⟨f,i⟩,read⟩ := Option.isSome_iff_exists.mp present
    exact h ((k,f.ty),i) ⟨_,read,rfl⟩
  · rintro h row ⟨_,read,_⟩
    exact h row.1.1 (Option.isSome_iff_exists.mpr ⟨_,read⟩)

private theorem more (m : Table) (x : Row) (xs : List Row) :
    exactRows m (x :: xs) ↔ fits m x ∧ exactRows (m.erase x.1.1) xs := by
  simp only [exactRows,List.map_cons,List.nodup_cons,List.mem_cons]
  constructor
  · rintro ⟨⟨fresh,distinct⟩,rows⟩
    refine ⟨(rows _).mp (.inl rfl),distinct,?_⟩
    intro r
    rw [erased,←rows]
    constructor
    · exact fun in_ => ⟨fun eq => fresh (List.mem_map.mpr ⟨_,in_,eq.symm⟩),.inr in_⟩
    · rintro ⟨neq,rfl | rest⟩
      · contradiction
      · exact rest
  · rintro ⟨hit,distinct,rows⟩
    simp only [erased] at rows
    refine ⟨⟨?_,distinct⟩,?_⟩
    · intro mem
      obtain ⟨r,in_,eq⟩ := List.mem_map.mp mem
      exact ((rows _).mp in_).1 eq.symm
    · intro r
      constructor
      · rintro (rfl | mem)
        · exact hit
        · exact ((rows _).mp mem).2
      · intro found
        by_cases eq : x.1.1 = r.1.1
        · exact .inl (same found hit eq.symm)
        · exact .inr ((rows _).mpr ⟨eq,found⟩)

private abbrev Cursor := MProd Table (Array Nat)

private def accepts (m : Table) (args : List Arg) (before slots : Array Nat) :=
  ∃ rows : List Row, rows.map Prod.fst = args ∧ before.toList ++ rows.map Prod.snd = slots.toList ∧ exactRows m rows

private theorem finish (m : Table) (before slots : Array Nat) :
    accepts m [] before slots ↔ m.isEmpty ∧ before = slots := by
  simp [accepts,empty_rows,Array.toList_inj,and_comm]

private theorem extend (m : Table) (a : Arg) (args : List Arg) (before slots : Array Nat) :
    accepts m (a :: args) before slots ↔ ∃ i, fits m (a,i) ∧ accepts (m.erase a.1) args (before.push i) slots := by
  constructor
  · rintro ⟨rows,names,out,valid⟩
    cases rows with
    | nil => cases names
    | cons x xs =>
      obtain ⟨b,i⟩ := x
      obtain ⟨rfl,tail⟩ := List.cons.inj names
      obtain ⟨hit,rest⟩ := (more ..).mp valid
      exact ⟨i,hit,xs,tail,by simpa using out,rest⟩
  · rintro ⟨i,hit,xs,tail,out,valid⟩
    exact ⟨(a,i) :: xs,by simp [tail],by simpa using out,(more ..).mpr ⟨hit,valid⟩⟩

private theorem walk (args : List Arg) (m : Table) (before slots : Array Nat)
    (step : Arg → Cursor → Except String (ForInStep Cursor)) (done : Cursor → Except String (Array Nat))
    (each : ∀ a m out next, step a ⟨m,out⟩ = .ok next ↔
      ∃ i, fits m (a,i) ∧ next = .yield ⟨m.erase a.1,out.push i⟩)
    (last : ∀ m out, done ⟨m,out⟩ = .ok slots ↔ m.isEmpty ∧ out = slots) :
    (forIn args ⟨m,before⟩ step >>= done) = .ok slots ↔ accepts m args before slots := by
  induction args generalizing m before with
  | nil => exact (last ..).trans (finish ..).symm
  | cons a args ih =>
    rw [List.forIn_cons,bind_assoc,except_bind_ok_iff,extend]
    constructor
    · rintro ⟨move,h,rest⟩
      obtain ⟨i,hit,rfl⟩ := (each ..).mp h
      exact ⟨i,hit,(ih ..).mp rest⟩
    · rintro ⟨i,hit,rest⟩
      exact ⟨_,(each ..).mpr ⟨i,hit,rfl⟩,(ih ..).mpr rest⟩

private theorem run (inputs : Inputs) (args : Array Arg) (slots : Array Nat) :
    inputs.bind target args = .ok slots ↔ accepts inputs.live args.toList #[] slots := by
  obtain ⟨fs,live⟩ := inputs
  unfold Inputs.bind
  dsimp only
  rw [←Array.forIn_toList]
  apply walk
  · rintro ⟨name,ty⟩ m out move
    dsimp only [fits]
    cases f : m[name]? with
    | none => simp [bind,Except.bind,throw,Except.error]
    | some value =>
      obtain ⟨formal,i⟩ := value
      by_cases eq : ty = formal.ty <;>
        simp [eq,bind,Except.bind,pure,Except.pure,and_assoc] <;> exact eq_comm
  · intro m out
    cases h : m.isEmpty <;> simp [h,bind,Except.bind,pure,Except.pure]

/-- The caller orders the rows. Each row pairs a resolved input with its
    declared slot, every live slot occurs and no input name repeats. -/
def Mapping (fs : Array Formal) (args : Array Arg) (slots : Array Nat) :=
  ∃ rows : List (Arg × Nat), rows.map Prod.fst = args.toList ∧ rows.map Prod.snd = slots.toList ∧
    (rows.map (·.1.1)).Nodup ∧ ∀ row, row ∈ rows ↔ ∃ f, Live fs row.2 f ∧ row.1 = (f.name,f.ty)

private theorem fits_iff (unique : Unique fs) (r : Row) :
    fits (Inputs.of fs).live r ↔ ∃ f, Live fs r.2 f ∧ r.1 = (f.name,f.ty) := by
  constructor
  · rintro ⟨f,read,ty⟩
    obtain ⟨live,name⟩ := indexed read
    exact ⟨f,live,Prod.ext name.symm ty⟩
  · rintro ⟨f,live,eq⟩
    unfold fits
    rw [eq]
    exact ⟨f,lookup unique live,rfl⟩

theorem bind_iff (unique : Unique fs) :
    (Inputs.of fs).bind target args = .ok slots ↔ Mapping fs args slots := by
  simp [run,accepts,exactRows,fits_iff unique,Mapping]

/-- The ordinary word, borrowed-view and stored-variant plans retain the
    slots of the procedure actually selected by the client. -/
theorem selected_mapping (unique : Unique proc.formals.toArray)
    (result : bindSelected c target proc args shape = .ok plan) :
    plan.callee = target ∧ plan.formals = proc.formals.toArray ∧ Mapping plan.formals args plan.inputs := by
  unfold bindSelected at result
  obtain ⟨slots,read,done⟩ := except_bind_ok_iff.mp result
  have placement := (bind_iff unique).mp read
  cases shape <;> dsimp only at done
  all_goals
    repeat' first
      | obtain ⟨_,_,done⟩ := except_bind_ok_iff.mp done
      | split at done
      | contradiction
      | cases Except.ok.inj done; exact ⟨rfl,rfl,placement⟩

/-- At a caller position, recover the slot of the matching live formal. -/
theorem Mapping.slot {k : Nat} (m : Mapping fs args slots) (unique : Unique fs) (live : Live fs i f)
    (arg : args[k]? = some (f.name,f.ty)) : slots[k]? = some i := by
  obtain ⟨rows,names,indices,_,covers⟩ := m
  have matchAt : (rows.map Prod.fst)[k]? = some (f.name,f.ty) := by simpa [names] using arg
  rw [List.getElem?_map] at matchAt
  obtain ⟨⟨a,j⟩,pos,eq⟩ := Option.map_eq_some.mp matchAt
  obtain ⟨g,entry,pair⟩ := (covers _).mp (List.mem_of_getElem? pos)
  have same : j = i := unique _ _ _ _ entry live (congrArg Prod.fst (pair.symm.trans eq))
  have index : (rows.map Prod.snd)[k]? = some i := by simp [pos,same]
  simpa [indices] using index

end ViveProofs.Surface.ProviderInputs
