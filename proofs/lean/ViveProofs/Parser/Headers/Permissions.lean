-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Validation
import ViveProofs.Parser.Headers.Ports
import Std.Data.HashMap.Lemmas

/-! The table used to check an exit has exactly the original input
    identities. Successful names come from new result sites, explicit
    absent places or taken inputs. A retained input cannot be named
    again on either completion edge. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter PlaceTable Ports Schema indexPlaces failureParameter)
open Std (HashMap)

variable {p : Ports} {x y : Parameter} {d : PlaceTypes}

def Inputs (p : Ports) := p.declared.map (fun x => (x.name,x))

private theorem indexed (p : Ports) (d : PlaceTypes) : (p.schema d).known = HashMap.ofList (Inputs p) := by
  have many (ps : List Parameter) (m : PlaceTable) :
      ps.foldl (fun table x => table.insert x.name x) m = m.insertMany (ps.map fun x => (x.name,x)) := by
    induction ps generalizing m with
    | nil => simp
    | cons _ _ ih => simp [HashMap.insertMany_cons,ih]
  change p.known = _
  rw [p.indexed]
  unfold indexPlaces Inputs
  cases p.declared <;> simp [HashMap.ofList_cons,HashMap.insertMany_cons,many]

private theorem contains (n : String) : (p.schema d).known.contains n ↔ n ∈ p.declared.map Parameter.name := by
  rw [indexed p d,HashMap.contains_ofList]
  simp [Inputs,Function.comp_def]

private theorem distinct (h : Legal (p.schema d)) : (Inputs p).Pairwise (fun a b => (a.fst == b.fst) = false) := by
  have hd : (p.declared.map Parameter.name).Nodup := h.inputs
  simpa [Inputs,List.Nodup,List.pairwise_map] using hd

theorem original (h : Legal (p.schema d)) (mem : x ∈ p.declared) : (p.schema d).known[x.name]? = some x := by
  rw [indexed p d]
  exact HashMap.getElem?_ofList_of_mem (by simp) (distinct h) (List.mem_map.mpr ⟨x,mem,rfl⟩)

theorem known_iff (h : Legal (p.schema d)) (n : String) : (p.schema d).known[n]? = some x ↔ x ∈ p.declared ∧ x.name = n := by
  constructor
  · intro eq
    have used : (p.schema d).known.contains n := by rw [HashMap.contains_eq_isSome_getElem?,eq]; rfl
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp ((contains n).mp used)
    rw [original h mem] at eq
    cases Option.some.inj eq
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact original h mem

theorem added_fresh (mem : x ∈ (p.schema d).added) : x.name ∉ p.declared.map Parameter.name := by
  have fresh := (List.mem_filter.mp mem).2
  intro claimed
  have used : (p.schema d).known.contains x.name := (contains _).mpr claimed
  change (!(p.schema d).known.contains x.name) = true at fresh
  simp [used] at fresh

def MayReturn (p : Ports) (d : PlaceTypes) (n : String) :=
  (∃ x ∈ p.declared, x.name = n ∧ (x.mode = "out" ∨ x.mode = "take")) ∨ n ∈ (p.schema d).added.map Parameter.name

theorem success_source (h : Legal (p.schema d)) (mem : x ∈ p.outputs) :
    (∃ y ∈ p.declared, y.name = x.name ∧ (y.mode = "out" ∨ y.mode = "take") ∧ x.ty = y.ty) ∨ x ∈ (p.schema d).added := by
  cases k : (p.schema d).known[x.name]? with
  | some y =>
    obtain ⟨in_,same⟩ := (known_iff h _).mp k
    exact .inl ⟨y,in_,same,h.success x mem y k⟩
  | none =>
    right
    have free : !(p.schema d).known.contains x.name := by simp [HashMap.contains_eq_isSome_getElem?,k]
    exact List.mem_filter.mpr ⟨List.mem_append_left _ mem,free⟩

theorem success_authorized (h : Legal (p.schema d)) (mem : x ∈ p.outputs) : MayReturn p d x.name := by
  rcases success_source h mem with ⟨y,in_,same,mode,_⟩ | added
  · exact .inl ⟨y,in_,same,mode⟩
  · exact .inr (List.mem_map.mpr ⟨_,added,rfl⟩)

theorem failure_authorized (h : Legal (p.schema d)) (mem : n ∈ (p.schema d).failure) : MayReturn p d n := by
  have use_ := h.returned n mem
  obtain ⟨x,no,rfl⟩ := List.mem_map.mp use_
  rcases List.mem_append.mp no with old | added
  · rcases List.mem_append.mp old with used | given
    · obtain ⟨input,taken⟩ := List.mem_filter.mp used
      exact .inl ⟨_,(List.mem_filter.mp input).1,rfl,.inr (beq_iff_eq.mp taken)⟩
    · obtain ⟨input,mode⟩ := List.mem_filter.mp given
      exact .inl ⟨_,input,rfl,.inl (beq_iff_eq.mp mode)⟩
  · exact .inr (List.mem_map.mpr ⟨_,added,rfl⟩)

theorem retained (h : Legal (p.schema d)) (mem : y ∈ p.declared) (live : y.mode ≠ "out") (held : y.mode ≠ "take") :
    y.name ∉ p.outputs.map Parameter.name ∧ y.name ∉ (p.schema d).failure := by
  have wrong : ¬MayReturn p d y.name := by
    rintro (⟨x,old,same,modes⟩ | fresh)
    · have earlier := original h old
      rw [same,original h mem] at earlier
      cases Option.some.inj earlier
      exact modes.elim live held
    · obtain ⟨x,added,same⟩ := List.mem_map.mp fresh
      exact added_fresh added (List.mem_map.mpr ⟨y,mem,same.symm⟩)
  constructor
  · intro returned
    obtain ⟨x,ret,eq⟩ := List.mem_map.mp returned
    exact wrong (eq ▸ success_authorized h ret)
  · exact fun failure => wrong (failure_authorized h failure)

theorem failure_type (h : Legal (p.schema d)) (err : (x.name,some ty) ∈ p.failure) (initial : x ∈ p.declared) : ty = x.ty := by
  let place : Parameter := {name := x.name,ty}
  have output : place ∈ (p.schema d).errors := List.mem_filterMap.mpr ⟨_,err,rfl⟩
  exact ((h.error _ output).1 x (original h initial)).symm

theorem shared_type (h : Legal (p.schema d)) (err : (x.name,some ty) ∈ p.failure) (ok : x ∈ p.outputs) : ty = x.ty := by
  let place : Parameter := {name := x.name,ty}
  have output : place ∈ (p.schema d).errors := List.mem_filterMap.mpr ⟨_,err,rfl⟩
  exact ((h.error _ output).2 x ok rfl).symm

end ViveProofs.Parser.Headers
