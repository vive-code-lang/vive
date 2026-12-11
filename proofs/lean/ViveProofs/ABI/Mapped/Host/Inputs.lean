-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Host.Items
import ViveProofs.ABI.Mapped.Representation

/-!
# Host inputs in application storage

Compare each typed HostInput directly with the initialized C objects
supplied by the application. Records follow declaration order, slices
advance by the selected element stride, and text occupies the UTF-8
bytes of the supplied string. No Reference slots or region indices
appear in this input relation.
-/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC Reference
open Vive.C.Mapped.Body (Datum Element Space Span)
open ViveProofs.HostEntry (Binding)
open Bodies (Rep)

def fieldInputs (rec_ : Record) (xs : List HostInput) := (rec_.fields.map Field.ty).zip xs

def item (m : Space) (e : Element) (v : Span) (i : Nat) :=
  e.at m (UInt64.ofNat (v.base.toNat + i * (m.width e.ctype).toNat))

inductive Supplied (s : Schema) (m : Space) : Ty → Option Datum → HostInput → Prop where
  | word : Supplied s m .word (some (.word n)) (.word n)
  | flag : Supplied s m .boolean (some (.flag b)) (.boolean b)
  | text {v : Span} {text : String} (range : v.valid 1) (data : m.read v = some text.toUTF8.data) :
      Supplied s m (.host .text) (some (.text v)) (.text text)
  | object (declared : s.records.find? (·.name == name) = some rec_) (arity : xs.length = rec_.fields.length)
      (valid : obj ≠ 0)
      (fields : ∀ i, i < xs.length → ∃ f d, s.field name i = some f ∧ f.select.Content m obj d)
      (children : ∀ i pair f, (fieldInputs rec_ xs)[i]? = some pair → s.field name i = some f →
        Supplied s m pair.1 (f.select.read m obj) pair.2) :
      Supplied s m (.host (.record name)) (some (.object obj)) (.record name xs)
  | sequence {v : Span} (elem : s.element el = some e) (fit : v.valid (m.width e.ctype))
      (count : v.count.toNat = xs.length)
      (children : ∀ i x, xs[i]? = some x → Supplied s m (.host el.type) (item m e v i) x) :
      Supplied s m (.host (.slice el)) (some (.sequence v)) (.slice xs)

variable {s : Schema} {m : Space}

private theorem meta (decl : s.records.find? (·.name == name) = some r) (hit : s.field name i = some f) :
    ∃ slot, r.fields[i]? = some slot ∧ logical slot.ty = some f.ty := by
  unfold Schema.field at hit
  rw [decl] at hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp hit
  rename_i obj objEq
  cases objEq
  obtain ⟨slot,found,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨t,ty,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
  cases eq
  exact ⟨slot,found,ty⟩

private theorem size {r : Record} {xs : List HostInput} (n : xs.length = r.fields.length) :
    (fieldInputs r xs).length = xs.length := by simp [fieldInputs,n]

private theorem kind (decl : s.records.find? (·.name == name) = some r) (hit : s.field name i = some f)
    (pos : (fieldInputs r xs)[i]? = some pair) : logical pair.1 = some f.ty := by
  obtain ⟨slot,found,tip⟩ := meta decl hit
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp pos
  obtain ⟨hx,hs⟩ := List.getElem?_eq_some_iff.mp found
  rw [← eq]
  simpa [fieldInputs,List.getElem_zip,hs] using tip

def Models (s : Schema) (m : Space) (ty : Ty) (x : Option Datum) (h : Memory) (v : Value) :=
  ∀ t, logical ty = some t → Rep s m h t x (some v)

private theorem textBound {str : String} (raw : m.read v = some str.toUTF8.data)
    (valid : v.valid 1) (place : Located mem at_ #[str.toUTF8]) :
    Rep s m mem (.host .text) (some (.text v)) (some (.byteView ⟨at_,0,str.toUTF8.size⟩)) := by
  have hit := place (i := 0) (x := str.toUTF8) (by simp)
  rw [Nat.add_zero] at hit
  change mem.regions[ByteRegion.stored at_]? = some str.toUTF8 at hit
  refine .text valid (Space.length raw).symm ?_ raw
  simp [Bodies.bytes,hit,ByteArray.extract,ByteArray.copySlice,ByteArray.size,ByteArray.empty,ByteArray.emptyWithCapacity]

theorem Supplied.provides (arg : Supplied s m ty x data) : Provides s.records ty data (Models s m ty x) := by
  induction arg with
  | word => exact fun _ => ⟨_,_,.word,by intro mem _ t eq; cases eq; exact .word⟩
  | flag => exact fun _ => ⟨_,_,.boolean,by intro mem _ t eq; cases eq; exact .flag⟩
  | text valid raw =>
    exact fun _ => ⟨_,_,.text,by intro mem place t eq; cases eq; exact textBound raw valid place⟩
  | @object name rec_ ptr xs decl arity valid fields ch ih =>
    let p := fun i h v => ∀ f, s.field name i = some f → Rep s m h f.ty (f.select.read m ptr) (some v)
    have ready : ∀ i pair, (fieldInputs rec_ xs)[i]? = some pair → Provides s.records pair.1 pair.2 (p i) := by
      intro i pair hit
      have ix := (List.getElem?_eq_some_iff.mp hit).1
      rw [size arity] at ix
      obtain ⟨f,_,sel,_⟩ := fields i ix
      refine (ih i pair f hit sel).map ?_
      intro mem v eq f' lookup
      cases Option.some.inj (sel.symm.trans lookup)
      exact eq _ (kind decl sel hit)
    intro start
    obtain ⟨vs,extra,items,_,all⟩ := gather ready start
    refine ⟨_,_,.record decl arity items,?_⟩
    intro mem place t eq
    cases eq
    have inside : ∀ i f, s.field name i = some f → i < xs.length := by
      intro i f sel
      obtain ⟨_,pos,_⟩ := meta decl sel
      rw [arity]; exact (List.getElem?_eq_some_iff.mp pos).1
    apply Rep.object valid
    · intro i f sel
      obtain ⟨g,d,lookup,slot⟩ := fields i (inside i f sel)
      cases Option.some.inj (lookup.symm.trans sel)
      exact ⟨d,slot⟩
    · intro i f d sel slot
      obtain ⟨v,at_,h⟩ := all mem place i (by rw [size arity]; exact inside i f sel)
      simpa [at_,slot.exact] using h f sel
  | @sequence el e xs v sel fit count ch ih =>
    let args := xs.map (fun x => (Ty.host el.type,x))
    let p := fun i h val => Rep s m h (.host el.type) (item m e v i) (some val)
    have ready : ∀ i pair, args[i]? = some pair → Provides s.records pair.1 pair.2 (p i) := by
      intro i pair eq
      simp only [args,List.getElem?_map] at eq
      obtain ⟨x,hit,rfl⟩ := Option.map_eq_some'.mp eq
      exact (ih _ x hit).map (fun _ _ h => h _ rfl)
    intro start
    obtain ⟨vs,extra,items,sz,all⟩ := gather ready start
    have n : vs.length = xs.length := by simpa [args] using sz
    refine ⟨_,_,.slice rfl items,?_⟩
    intro mem place ty eq
    cases eq
    refine Rep.sequence sel fit (by omega) (by simp) ?_
    intro idx bound
    obtain ⟨val,pos,rep⟩ := all mem place idx.toNat (by simpa [args,← count] using bound)
    simpa [p,item,pos] using rep

end ViveProofs.ABI.Mapped.Host
