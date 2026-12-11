-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Assignment
import Vive.Compiler.Correspondence.Framed.Indexed.Recording
import Vive.Compiler.Correspondence.Framed.Indexed.Run

/-! Perform the store with the earlier coordinate reads and the row
    current after the right-hand side, including its effects. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference ObjectCodec
open Frame.Order (Actual Reached Visit)
variable {initial slots : Slots}

namespace Indexed.Views
structure Ready (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat)
    (policy : RunPolicy) (initial slots : Slots) (events : List Frame.Order.Event)
    (a : Assignment) (first : Index) (rest : List Index) (r : Receiver) (seen : Nat → Visit) : Prop where
  prepared : Prepared w p q a
  indices : a.indices = first::rest
  visit : Seen q policy pc slots
  width : slots.size = q.decl.slots.length
  values : Staged a p q policy initial slots events seen
  receiver : r.Origin p q w a
  applies : Applies r p q a first rest pc

variable {w : Store} {p : Frame.Order.Program} {q : CheckedProc} {a : Assignment}
  {row : Index} {rest : List Index} {r : Receiver} {seen : Nat → Visit}

theorem Ready.authored (h : Ready w p q pc policy initial slots events a row rest r seen) :
    Statement.parse w.parser w.header = .ok (.write w.target w.value w.update) ∧ w.path.rebuild = requested w.target ∧
      (row::rest).map Index.expr = w.path.coordinates ∧ (row::rest).map Index.fields = w.path.selectors := by
  rw [←h.indices]
  exact ⟨w.parsed,h.prepared.syntax⟩

def position (r : Result UInt64) := (r.toOption.getD 0).toNat
def prior (seen : Nat → Visit) (x : Index) := position (x.at_ seen)
private def used (slots : Slots) (i : Arg) := position (readArg slots i)

def Evaluated (seen : Nat → Visit) (xs : List Index) := ∀ i ∈ xs, ∃ n, i.at_ seen = .ok n

private theorem places_map (xs : List (Arg × List String)) (fs : List String) (f : Arg → Nat) :
    (places fs xs).map (Part.map f) = places fs (xs.map fun (i,names) => (f i,names)) := by
  induction xs generalizing fs with
  | nil => simp only [places,List.map_nil]; split <;> rfl
  | cons pair xs ih => cases pair; simp only [places,List.map_cons,ih]; rfl

private theorem Ready.written (h : Ready w p q pc policy initial slots events a row rest r seen) :
    (keys row rest saved).map (Part.map (used slots)) = keys row rest (prior seen) := by
  rw [keys,places_map,keys,List.map_map]
  apply congrArg (places row.fields)
  apply List.map_congr_left
  intro x mem
  have eq := h.values.saved (x:=x) (by rw [h.indices]; exact .tail _ mem)
  exact congrArg (fun v => (position v,x.fields)) eq

private theorem Ready.inputs (h : Ready w p q pc policy initial slots events a row rest r seen)
    (known : Evaluated seen a.indices) : Inputs slots (keys row rest saved) (used slots) := by
  rintro ⟨fields,idx⟩ mem
  cases idx with
  | none => exact ⟨0,rfl,rfl⟩
  | some i =>
    have present : i ∈ (keys row rest saved).filterMap Part.index? := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    rw [keys,places_indices,List.map_map] at present
    obtain ⟨x,at_,eq⟩ := List.mem_map.mp present
    have inside : x ∈ a.indices := by rw [h.indices]; exact .tail _ at_
    change x.value.saved = i at eq
    obtain ⟨n,value⟩ := known x inside
    have sent : readArg slots i = .ok n := eq ▸ (h.values.saved inside).trans value
    exact ⟨n,sent,by simp [Part.place,Part.map,used,position,sent,Except.toOption]⟩

/-- Once the right-hand side and indices have evaluated, the typed
    destination is determined by the parsed field selectors and the
    coordinates at their original reads. The store checks the current
    view and edits its current memory. -/
theorem Ready.run (h : Ready w p q pc policy initial slots events a row rest r seen)
    (known : Evaluated seen a.indices) (root : readByteView slots r.root = .ok v)
    (backing : Interleaving.valid m (Interleaving.Objects.scale v r.shape.layout.size))
    (rhs : liveAt slots a.item = .ok item) (payload : Writable r.target item) :
    Executed p.graph.records q policy pc slots m r.ty r.shape v (prior seen row)
      (keys row rest (prior seen)) r.leaf r.target item := by
  have mem : row ∈ a.indices := by rw [h.indices]; exact .head _
  obtain ⟨i,pos⟩ := known row mem
  have at_ := (h.values.saved mem).trans pos
  have result := Code.run (policy:=policy) h.applies.1 h.visit h.width root at_ (h.inputs known) h.receiver.2.2.2.1 backing rhs payload
  rw [h.written] at result
  simpa only [prior,position,pos,Except.toOption,Option.getD_some] using result

end Indexed.Views

/-- Every physical prefix aligned with the post-RHS position of a
    recorded typed-view assignment supplies the matching store code
    and the ordered, retained values of its original coordinates. -/
theorem Body.Properties.typed_store {b : Body src ctx graph q} (checked : b.Properties)
    (plan : readProgram src q.decl.origin = .ok prog) (size : initial.size = q.decl.slots.length)
    (visit : Actual graph q policy initial pc slots events) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ ∀ store ∈ prog.stores.toList, store.kind = "view" →
      Capture.lookup b.script store.rhsReady = .ok i →
        ∃ a first rest r seen, Indexed.Views.Ready store (Frame.Expansion.source b) q pc policy initial slots events a first rest r seen := by
  obtain ⟨i,here,_,h⟩ := checked.assignment_at plan size visit
  refine ⟨i,here,?_⟩
  intro store mem type_ at_
  obtain ⟨a,prepared,code,history⟩ := h store mem
  obtain ⟨first,rest,r,indices,origin,sites⟩ := code type_
  obtain ⟨seen,staged⟩ := history at_
  have same := Except.ok.inj (at_.symm.trans prepared.2.2.1)
  exact ⟨a,first,rest,r,seen,prepared,indices,⟨_,size,visit.visit⟩,visit.size.trans size,staged,origin,sites pc (same ▸ here)⟩

end Vive.Compiler.Correspondence.Framed
