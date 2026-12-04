-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Place
import Vive.Core.Reference.FrameOccupancy.Layout

/-!
# Reading the record types of public host arguments

The catalog records a row when its Core name resolves to the
declared product of fields. A physical slot supplies the word
representation of a Boolean. A public host binding also supplies
its canonical value.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues

open Core.Reference (Value Slots)


open Core.Reference.FrameOccupancy.Composition (layout Layout)

def canonical : Core.Ty → Form
  | .word => .word
  | .boolean => .bit
  | .host .text => .text
  | .host (.record name) => .record name
  | .host (.slice .text) => .slice .text
  | .host (.slice (.record n)) => .slice (.record n)
  | _ => .unknown

def physical : Layout → Form
  | .word => .word
  | .text => .text
  | .reference (.named n []) => .record n
  | .slice (.host .text) => .slice .text
  | .slice (.host (.record n)) => .slice (.record n)
  | _ => .unknown

def raw (rs : List Core.Record) (ty : Core.Ty) := physical (layout rs ty)

private def row (rs : List Core.Record) (f : Core.Ty → Form) (n : String) :=
  match rs.find? (·.name == n) with
  | none => none
  | some r =>
    let fields := r.fields.map Core.Field.ty
    if Core.Reference.FrameOccupancy.Composition.layout rs (.named n []) = Layout.product fields then some (n,fields.map f) else none

def inventory (rs : List Core.Record) (f : Core.Ty → Form) : Catalog :=
  (rs.filter (·.isHostView)).filterMap (fun r => row rs f r.name)

theorem entry {rs : List Core.Record} (hit : columns (inventory rs f) n = some ts) :
    ∃ r, rs.find? (·.name == n) = some r ∧ layout rs (.named n []) = .product (r.fields.map Core.Field.ty) ∧
      ts = (r.fields.map Core.Field.ty).map f := by
  cases found : (inventory rs f).find? (·.1 == n) <;> simp [columns,found] at hit
  rename_i pair
  have key : pair.1 = n := by simpa using List.find?_some found
  have same : pair = (n,ts) := Prod.ext key hit
  obtain ⟨r,_,row_⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  rw [same] at row_
  unfold row at row_
  split at row_ <;> try contradiction
  rename_i field lookup
  dsimp only at row_
  split at row_ <;> try contradiction
  rename_i shape
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj row_)
  exact ⟨field,lookup,shape,rfl⟩

def TypedColumns (ct : Catalog) (ts : List Form) (vs : List Value) :=
  ts.length = vs.length ∧ ∀ t v, (t,v) ∈ ts.zip vs → Holds ct t v

theorem TypedColumns.cons (h : Holds c t v) (ts : TypedColumns c rest vs) : TypedColumns c (t::rest) (v::vs) := by
  refine ⟨by simp [ts.1],?_⟩
  intro a b hit
  rcases List.mem_cons.mp hit with eq | tail
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h
  · exact ts.2 _ _ tail

theorem TypedColumns.row (decl : columns c n = some ts) (ok : TypedColumns c ts vs) :
    Holds c (.record n) (.reference (.record vs)) := .record decl ok.1 ok.2

theorem TypedColumns.uniform {vs : List Value} (ok : TypedColumns c (List.replicate n t) vs) :
    ∀ v ∈ vs, Holds c t v := by
  intro v h
  obtain ⟨i,inside,rfl⟩ := List.getElem_of_mem h
  apply ok.2
  apply List.mem_of_getElem? (i := i)
  rw [getElem?_pos _ _ (by rw [List.length_zip,ok.1]; omega),List.getElem_zip,List.getElem_replicate]

private def tracked (tag : Form) := tag matches .record .. | .slice .. | .bit

def profile (ct : Catalog) (read : Core.Ty → Form) (slots : List Core.Slot) (live : Core.Slot → Bool)
    (visible : Nat → Bool) : Profile Place :=
  slots.zipIdx.filterMap fun (s,i) =>
    let tag := read s.ty
    if live s && visible i && tracked tag then
      some (Format.only (.slot i) (.host ct tag))
    else none

theorem profile_ok {slots : List Core.Slot} {live : Core.Slot → Bool} {visible : Nat → Bool}
    {read : Core.Ty → Form} {out : Slots}
    (typed : ∀ i : Nat, ∀ arg, slots[i]? = some arg → live arg → visible i →
      ∃ v, out[i]! = some v ∧ Holds ct (read arg.ty) v) :
    Agrees (profile ct read slots live visible) θ out := by
  intro fmt inside
  obtain ⟨⟨s,i⟩,mem,eq⟩ := List.mem_filterMap.mp inside
  dsimp only at eq
  split at eq <;> try contradiction
  rename_i pick
  cases eq
  obtain ⟨on,show_⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pick).1
  exact (Format.only_iff _ _).mpr (typed i s (List.mem_zipIdx_iff_getElem?.mp mem) on show_)

def bound (rs : List Core.Record) (root : Core.Proc) :=
  profile (inventory rs canonical) canonical root.args Core.Slot.live (fun _ => true)

end Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues
