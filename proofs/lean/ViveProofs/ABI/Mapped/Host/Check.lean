-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Content
import ViveProofs.ABI.Mapped.Host.Arguments

/-! Construct a representation witness for a concrete list of host
inputs. Descend through the supplied values, reading each mapped C
field or indexed element and checking the exact UTF-8 text. -/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC
open Vive.C.Mapped.Body (Space Cells Span Datum)

private instance : Decidable (Span.valid v size) := by unfold Span.valid; infer_instance

private def each {P : Nat → Prop} (n : Nat) (check : (i : Nat) → i < n → Option (PLift (P i))) :
    Option (PLift (∀ i, i < n → P i)) :=
  match n with
  | 0 => some ⟨by simp⟩
  | n+1 => do
    let last ← check n (by omega)
    let rest ← each n (fun i h => check i (by omega))
    return ⟨by intro i h; by_cases hi : i = n; subst i; exact last.down; exact rest.down i (by omega)⟩

private def eachInput {P : Nat → Prop} (xs : List HostInput)
    (check : (i : Nat) → (x : HostInput) → xs[i]? = some x → Option (PLift (P i))) :
    Option (PLift (∀ i, i < xs.length → P i)) :=
  let values := xs.toArray
  each xs.length fun i bound =>
    have inside : i < values.size := by simpa [values] using bound
    check i values[i] (by simp [values,bound])

private def MemberReady (s : Schema) (m : Space) (r : Record) (name : String) (p : UInt64)
    (xs : List HostInput) (i : Nat) :=
  ∃ f data, s.field name i = some f ∧ f.select.Content m p data ∧
    ∀ pair, (fieldInputs r xs)[i]? = some pair → Supplied s m pair.1 (some data) pair.2

private theorem object (known : s.records.find? (·.name == name) = some r) (count : xs.length = r.fields.length)
    (live : ptr ≠ 0) (all : ∀ i, i < xs.length → MemberReady s m r name ptr xs i) :
    Supplied s m (.host (.record name)) (some (.object ptr)) (.record name xs) := by
  apply Supplied.object known count live
  · intro i lt
    obtain ⟨f,d,sel,val,_⟩ := all i lt
    exact ⟨f,d,sel,val⟩
  · intro i pair f pos lookup
    have inside := (List.getElem?_eq_some_iff.mp pos).1
    simp [fieldInputs,count] at inside
    obtain ⟨f',_,hit,val,h⟩ := all i (by omega)
    cases Option.some.inj (hit.symm.trans lookup)
    rw [val.exact]
    exact h _ pos

def supply? (s : Schema) (m : Space) : (ty : Ty) → (value : Option Datum) → (x : HostInput) →
    Option (PLift (Supplied s m ty value x))
  | .word,some (.word a),.word b => if h : a = b then some ⟨by subst b; exact .word⟩ else none
  | .boolean,some (.flag a),.boolean b => if h : a = b then some ⟨by subst b; exact .flag⟩ else none
  | .host .text,some (.text v),.text str =>
    if h : v.valid 1 ∧ v.count.toNat = str.toUTF8.size ∧ m.read v = some str.toUTF8.data then
      some ⟨.text h.1 h.2.2⟩
    else none
  | .host (.record name),some (.object ptr),.record actual xs =>
    match known : s.records.find? (·.name == name) with
    | none => none
    | some r => do
      if h : actual = name ∧ ptr ≠ 0 ∧ xs.length = r.fields.length then
        let all ← eachInput (P := MemberReady s m r name ptr xs) xs fun i input at_ => do
          match sel : s.field name i with
          | none => none
          | some f =>
            let ⟨v,content⟩ ← f.select.content? m ptr
            have inside := (List.getElem?_eq_some_iff.mp at_).1
            have same := (List.getElem?_eq_some_iff.mp at_).2
            have slot : i < r.fields.length := by omega
            let child ← supply? s m r.fields[i].ty (some v) input
            return ⟨f,v,sel,content,by
              intro pair pos
              have idx := (List.getElem?_eq_some_iff.mp pos).1
              rw [getElem?_pos (fieldInputs r xs) i idx] at pos
              cases Option.some.inj pos
              simpa [fieldInputs,List.getElem_zip,same] using child.down⟩
        return ⟨by rw [h.1]; exact object known h.2.2 h.2.1 all.down⟩
      else none
  | .host (.slice el),some (.sequence v),.slice xs =>
    match elem : s.element el with
    | none => none
    | some e => do
      if h : v.valid (m.width e.ctype) ∧ v.count.toNat = xs.length then
        let all ← eachInput (P := fun i => ∀ x, xs[i]? = some x → Supplied s m (.host el.type) (item m e v i) x)
          xs fun i input at_ => do
            let child ← supply? s m (.host el.type) (item m e v i) input
            return ⟨by intro x pos; rw [at_] at pos; cases Option.some.inj pos; exact child.down⟩
        return ⟨.sequence elem h.1 h.2 (fun i x pos => all.down i (List.getElem?_eq_some_iff.mp pos).1 x pos)⟩
      else none
  | _,_,_ => none
termination_by _ _ x => sizeOf x
decreasing_by
  all_goals
    simp_wf
    have := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_)
    omega

def inputs? (schema : Schema) (space : Space) (cells : Cells) (i : Nat) :
    (ss : List Slot) → (xs : List HostInput) → Option (PLift (Inputs schema space cells i ss xs))
  | [],[] => some ⟨.nil⟩
  | [],_ => none
  | slot :: ss,xs =>
    if h : slot.live then
      match xs with
      | [] => none
      | x::xs => do
        let head ← supply? schema space slot.ty (cells i) x
        let tail ← inputs? schema space cells (i+1) ss xs
        return ⟨.live h head.down tail.down⟩
    else do
      let tail ← inputs? schema space cells (i+1) ss xs
      return ⟨.vacant (Bool.eq_false_iff.mpr h) tail.down⟩

end ViveProofs.ABI.Mapped.Host
