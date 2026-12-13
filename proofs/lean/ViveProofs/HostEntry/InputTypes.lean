-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Arguments

/-! A source-level condition on external arguments. Binding is total
    on exactly these values, at any initial region index. Only live
    formals consume input arguments. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference

inductive Accepts (records : List Record) : Ty → HostInput → Prop where
  | fp : Accepts records (.fp p) (.fp p bits)
  | word : Accepts records .word (.word n)
  | integer {d : IntType} (valid : Encodable d.storage n) : Accepts records (.integer d) (.word n)
  | octet (valid : Encodable .octet n) : Accepts records .octet (.word n)
  | boolean : Accepts records .boolean (.boolean b)
  | span : Accepts records .span (.span words)
  | bytes : Accepts records .bytes (.bytes data)
  | mutable : Accepts records .mutbytes (.mutbytes data)
  | packed : Accepts records (.packedBytes false fmt) (.bytes data)
  | packedEdit : Accepts records (.packedBytes true fmt) (.mutbytes data)
  | text : Accepts records (.host .text) (.text s)
  | record (declared : records.find? (·.name == n) = some rec_) (length : xs.length = rec_.fields.length)
      (slots : ∀ pair ∈ (rec_.fields.map Field.ty).zip xs, Accepts records pair.1 pair.2) :
      Accepts records (.host (.record n)) (.record n xs)
  | slice (element : ty.hostElement? = some elem) (items : ∀ x ∈ xs, Accepts records elem x) :
      Accepts records ty (.slice xs)

theorem Binding.accepts (h : Binding rs t x start v extra) : Accepts rs t x := by
  induction h using Binding.rec (motive_2 := fun pairs _ _ _ _ => ∀ pair ∈ pairs, Accepts rs pair.1 pair.2)
  case nil => contradiction
  case cons left right pair hit =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact left
    · exact right _ rest
  case record shape arity _ ih => exact .record shape arity ih
  case slice elem _ ih =>
    apply Accepts.slice elem
    intro x hit
    exact ih _ (List.mem_map_of_mem hit)
  all_goals constructor <;> assumption

private theorem collect {pairs : List (Ty × HostInput)}
    (each : ∀ pair ∈ pairs, ∀ start, ∃ v added, Binding rs pair.1 pair.2 start v added) (start : Nat) :
    ∃ values extra, Items rs pairs start values extra := by
  induction pairs generalizing start with
  | nil => exact ⟨_, _, .nil⟩
  | cons pair pairs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp each
    obtain ⟨v, added, h⟩ := head start
    obtain ⟨vs, rest, t⟩ := ih tail (start + added.size)
    exact ⟨_, _, .cons h t⟩

theorem Accepts.bind (h : Accepts rs ty x) (start : Nat) : ∃ v added, Binding rs ty x start v added := by
  induction h generalizing start
  case record found arity _ ih =>
    obtain ⟨_, _, items⟩ := collect ih start
    exact ⟨_, _, .record found arity items⟩
  case slice elem xs t shape _ ih =>
    obtain ⟨_, _, items⟩ := collect (pairs := xs.map (fun x => (elem, x))) (rs := rs) (by
      intro pair hit
      obtain ⟨x, found, rfl⟩ := List.mem_map.mp hit
      exact ih x found) start
    exact ⟨_, _, .slice shape items⟩
  all_goals exact ⟨_, _, by constructor <;> assumption⟩

theorem input_iff (p : Checked) :
    (∃ v next, bindHostInput p ty x previous = .ok (v, next)) ↔ Accepts p.records ty x := by
  constructor
  · rintro ⟨_, _, ok⟩
    obtain ⟨_, bound, _⟩ := bind_iff.mp ok
    exact bound.accepts
  · intro accept
    obtain ⟨_, _, h⟩ := accept.bind previous.size
    exact ⟨_, _, bind_iff.mpr ⟨_, h, rfl⟩⟩

def ValidInputs (records : List Record) (formals : List Slot) (xs : List HostInput) :=
  let supplied := formals.filter Slot.live
  supplied.length = xs.length ∧ ∀ pair ∈ supplied.zip xs, Accepts records pair.1.ty pair.2

theorem Arguments.valid (b : Arguments rs ss xs start slots data) : ValidInputs rs ss xs := by
  induction b with
  | nil => simp [ValidInputs]
  | vacant empty _ ih => simpa [ValidInputs, empty] using ih
  | live held head _ ih =>
    simp only [ValidInputs, List.filter_cons, held, ↓reduceIte, List.length_cons, Nat.succ.injEq,
      List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨ih.1, head.accepts, ih.2⟩

theorem ValidInputs.bind (h : ValidInputs rs ss xs) (start : Nat) :
    ∃ args data, Arguments rs ss xs start args data := by
  induction ss generalizing start xs with
  | nil => cases xs <;> first | exact ⟨_, _, .nil⟩ | simp [ValidInputs] at h
  | cons s ss ih =>
    cases live : s.live
    · obtain ⟨_, _, rest⟩ := ih (xs := xs) (by simpa [ValidInputs, live] using h) start
      exact ⟨_, _, .vacant live rest⟩
    cases xs with
    | nil => simp [ValidInputs, live] at h
    | cons x xs =>
      simp only [ValidInputs, List.filter_cons, live, ↓reduceIte, List.length_cons, Nat.succ.injEq,
        List.zip_cons_cons, List.forall_mem_cons] at h
      obtain ⟨v, extra, used⟩ := h.2.1.bind start
      obtain ⟨_, _, tail⟩ := ih ⟨h.1, h.2.2⟩ (start + extra.size)
      exact ⟨_, _, .live live used tail⟩

theorem initial_iff (graph : Checked) (d : Proc) :
    (∃ args m, Initial graph d inputs args m) ↔ ValidInputs graph.records d.args inputs := by
  constructor
  · rintro ⟨_, _, _, bound, _⟩; exact bound.valid
  · intro ok
    obtain ⟨args, added, h⟩ := ok.bind graph.byteData.size
    exact ⟨args.toArray, _, added, by simpa using h, rfl⟩

end ViveProofs.HostEntry
