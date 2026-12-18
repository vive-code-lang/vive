-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Declarations
import ViveProofs.Parser.Family.Lines.Defaults
import ViveProofs.Parser.Family.Lines.StaticInputs
import ViveProofs.Parser.Family.Fragment.Series
import ViveProofs.Parser.Family.Fragment.Locals

/-! A recursive fragment expansion inserts indentation from its
    call row and arguments from its token stream. At each descent
    the new pending rows retain the same physical-line invariant. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Surface.Frame.FamilyFragment (indentation Pending)
open Fragment (under leaves)

theorem indentation_trimLeft (r : ExpandedRow) : indentation r ++ r.text.trimLeft = r.text := by
  rw [indentation,Text.takeWhile,Text.trimLeft]
  apply String.ext
  exact List.takeWhile_append_dropWhile

private theorem indentation_ {r : ExpandedRow} (h : Single r.text) : Single (indentation r) :=
  h.takeWhile _

open Vive.Surface.Frame in
private theorem scopedBindings {u : DeclarationFamily.Use} (h : Environment u.bindings) (n : Nat) (a : FamilyFragment.Active) :
    Environment (u.scoped n a).bindings := by
  intro key value bound
  rcases Fragment.scoped_binding bound with original | ⟨i,_,rfl,_⟩
  · exact h _ _ original
  have nums : Written ((n :: a.root :: a.parents.map Prod.snd).map toString) := by
    intro _ hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
    exact number j
  have stem := ((by decide : Single privateStem).append (nums.join (by decide : Single "_"))).append
    (by decide : Single "_")
  exact stem.append (number i)

open Vive.Surface.Frame.FamilyFragment in
private theorem captured_text (r : ExpandedRow) (env : Inputs) (v : DeclarationFamily.Capture) :
    (captured r env v).text = ((indentation {r with text:=r.text.take v.start} ++ (bindingHead (env.bindings.getD v.formal "") env v).1) ++
        (v.supplied?.map Prod.fst).getD ((r.text.drop v.start).take (v.stop-v.start))) ++ "" := by
  unfold captured
  dsimp only [ExpandedRow.replace]
  simp only [Vive.Surface.Frame.sourceSlice,Text.window_eq]
  cases v.supplied? <;> rfl

private theorem binding (env : Environment e) (fallback : Single d) : Single (e.getD key d) := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases pick : e[key]? with
  | none => exact fallback
  | some w => exact env _ _ pick

open Vive.Surface.Frame.FamilyFragment in
private theorem binder {u : DeclarationFamily.Use} (env : Environment u.bindings) (n : Single nm) :
    Single (bindingHead nm (captureInputs u) v).1 := by
  have plain : Single (Vive.Surface.Frame.Family.unbraced nm) := by
    unfold Vive.Surface.Frame.Family.unbraced
    split
    · rw [Text.inside_eq,Text.dropRight]
      exact fun hit => n.drop 1 (List.mem_of_mem_take hit)
    · exact n
  unfold bindingHead
  cases v.binding with
  | place => exact ((by decide : Single "place ").append plain).append (by decide)
  | constant => exact ((by decide : Single "static ").append plain).append (by decide)
  | value ty =>
    cases ty
    · exact ((by decide : Single "").append plain).append (by decide)
    rename_i ty
    simp only [introducer,String.empty_append]
    have written : Single ty.val := (Text.contains_false _ _).mp ty.property
    apply Single.append _ (by decide : Single " := ")
    apply Single.append (plain.append (by decide : Single ":"))
    unfold Inputs.annotation
    split
    · exact binding env written
    split
    · exact written
    · apply marked_single _ _ .annotation written
      exact List.foldlRecOn (motive := Environment) _ _ env (fun _ prev _ _ => prev.erase _)

open Vive.Surface.Frame.FamilyFragment in
private theorem assigned {u : DeclarationFamily.Use} (env : Environment u.bindings) (values : Saved u) (h : Single r.text) :
    OutputRows (initializers u r) := by
  intro row hit
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hit
  have body : Single ((r.text.drop v.start).take (v.stop-v.start)) := by
    unfold Single
    rw [take_eq,show (r.text.drop v.start).toList = r.text.toList.drop v.start from Text.drop_eq ..]
    exact fun hit => h (List.mem_of_mem_drop (List.mem_of_mem_take hit))
  have cut : Single (r.text.take v.start) := by
    unfold Single
    rw [take_eq]; exact fun m => h (List.mem_of_mem_take m)
  have begin_ := (indentation_ (r:={r with text:=r.text.take v.start}) cut).append
    (binder (v:=v) env (binding (key:=v.formal) env (by decide : Single "")))
  change Single (captured _ _ v).text
  rw [captured_text]
  cases eq : v.supplied? with
  | none => exact (begin_.append body).append (by decide : Single "")
  | some pair =>
    obtain ⟨text,roles⟩ := pair
    exact (begin_.append (values v mem _ _ eq)).append (by decide : Single "")

namespace Invocation
open Vive.Surface.Frame.FamilyFragment.Invocation

private theorem firstChars (h : Single s) : Single (s.take n) := by
  unfold Single
  rw [take_eq]
  exact fun m => h (List.mem_of_mem_take m)

private theorem operands (h : OutputRows rows) (d : Nat) (args : Tail) (clean : Single args.text) :
    Single (following path rows d args).text := by
  induction rows generalizing d args with
  | nil => exact clean
  | cons r rs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp h
    rw [following]
    split
    · exact clean
    split
    · exact (clean.append (by decide : Single " ")).append one
    · exact ih rest _ _ ((clean.append (by decide : Single " ")).append (firstChars one))

private theorem groupedRow (one : Single r.text) (rest : OutputRows rows) (d : Nat) :
    Single (joined r (following path rows d)).text := by
  unfold joined
  split
  · exact one
  · exact (firstChars one).append (operands rest d {} (by decide : Single ""))

private theorem gathered (mask : Nat → Bool) (p : OutputRows rs) (q : OutputRows out.toList) (n : Nat) :
    OutputRows (gather path mask rs n out).toList := by
  induction rs generalizing n out with
  | nil => exact q
  | cons r rs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp p
    have push {s : ExpandedRow} (h : Single s.text) : OutputRows (out.push s).toList := by
      rw [show (out.push s).toList = out.toList ++ [s] by simp]
      exact q.append (by simpa [OutputRows] using h)
    rw [gather]
    split
    · exact ih rest (push (by simp [consumed,ExpandedRow.replace,Single])) _
    split
    · exact ih rest (push (groupedRow one rest _)) _
    · exact ih rest (push one) _

theorem groupRows (h : OutputRows rs) : OutputRows (grouped path rs mask) := by
  unfold grouped
  split
  · exact gathered _ h (by simp [OutputRows]) _
  · exact h

end Invocation

theorem ready (h : Fragment.Ready path fs r active u kids) (defs : Prepared fs) (line : Single r.text) :
    OutputRows kids := by
  obtain ⟨scope,vals⟩ : Environment u.bindings ∧ Saved u := by
    obtain ⟨raw,parsed,selected⟩ := h.2.1.1
    let issued := Fragment.scopedIn fs raw r.origin.number active
    obtain ⟨env,values,defaults⟩ : Environment issued.bindings ∧ Saved issued ∧ Omitted issued := by
      dsimp only [issued,Fragment.scopedIn,Saved,Omitted]
      have scope := scopedBindings (arguments parsed) r.origin.number active
      split
      · exact ⟨scope,(saved parsed).scoped_,(omitted parsed).scoped⟩
      · obtain ⟨full,vs⟩ := completed scope (omitted parsed).scoped (saved parsed).scoped_
        exact ⟨full,vs,(omitted parsed).scoped⟩
    refine ⟨resolveInputs selected defs.2 env defaults,?_⟩
    rw [Declared.resolved_inputs selected]
    exact values
  have books : Projection.Available u.books := by rw [h.2.1.collections]; exact defs.2
  obtain ⟨rows,got,rfl⟩ := h.2.2
  have body := provided got (defs.1 _ _ h.2.1.resolved.1) scope books (indentation_ line)
  apply (assigned scope vals line).append
  apply Invocation.groupRows
  intro row hit
  obtain ⟨original,mem,rfl⟩ := List.mem_map.mp hit
  exact body original mem

def PendingRows (xs : List Pending) := ∀ p ∈ xs, Single p.1.text

private theorem pending (h : OutputRows kids) : PendingRows (under active kids) := by
  intro p m
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  exact h r mem

theorem forest (h : Fragment.Forest path fs ps ts) (defs : Prepared fs) (input : PendingRows ps) :
    OutputRows (leaves ts) := by
  induction h with
  | empty => simp [leaves,OutputRows]
  | leaf _ _ ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp input
    rw [leaves]
    exact List.forall_mem_cons.mpr ⟨one,ih rest⟩
  | branch call _ _ sub ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp input
    rw [leaves]
    exact OutputRows.append (sub (pending (ready call defs one))) (ih rest)

theorem series (h : Fragment.Series path fs mask idx rows ts) (defs : Prepared fs) (input : OutputRows rows) :
    OutputRows (leaves ts) := by
  induction h with
  | nil => simp [leaves,OutputRows]
  | next root _ ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp input
    cases root with
    | leaf _ => rw [leaves]; exact List.forall_mem_cons.mpr ⟨one,ih rest⟩
    | branch _ call trees =>
      rw [leaves]
      exact OutputRows.append (forest trees defs (pending (ready call defs one))) (ih rest)

end Lines

end ViveProofs.Parser.Family
