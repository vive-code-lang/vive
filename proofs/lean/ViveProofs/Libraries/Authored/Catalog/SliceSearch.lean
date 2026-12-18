-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import ViveProofs.Libraries.Slices.Match
import ViveProofs.Libraries.Authored.VectorSearch.Worker
import ViveProofs.Libraries.Authored.VectorSearch.Compare

/-! Public slice queries compute their answer on the declared keys
    of the elements in the selected window. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.SliceSearch
open Reference
open StructuralKeys (Plan)
open Slices (View Edge)
variable (rs : List Record) (ty : Ty)

structure Window (k : Plan) where
  view : View
  live : view.Valid k
  mem : Memory
  policy : RunPolicy
structure Query (k : Plan) extends Window k where
  needle : Value
  ready : k.Ready needle
structure Pattern (k : Plan) extends Window k where
  pattern : View
  valid : pattern.Valid k

private def input := "in-bounds representable window and ready operands for the declared key"
private def frame := "all input windows, operands and memory preserved"

def contains : Keyed.Model Query := fun k r =>
  Keyed.decides r.policy r.mem (Slices.Contains.args r.view r.needle) (Slices.Contains.Member k r.view r.needle)
def member := Keyed.make (rs := rs) (ty := ty) "Slices.Contains.Member" input
  "bit iff some element has the needle's key" "total" frame contains fun p q => do
    let g ← Slices.Contains.inspect rs p q ty
    return Keyed.worker g.witness.declared fun r => Keyed.decision (Slices.Contains.run g r.live r.ready)

def firstKey : Keyed.Model Query := fun k r =>
  ⟨Slices.Contains.args r.view r.needle none,r.mem,r.policy,Slices.Contains.position k r.view r.needle r.mem⟩
def firstIndex := Keyed.make (rs := rs) (ty := ty) "Slices.Contains.First" input
  "Some(i) at the first matching key, None if no element matches" "total" frame firstKey fun p q => do
    let g ← Slices.Contains.search? rs p q ty
    return Keyed.worker g.witness.declared fun r => Slices.Contains.find g r.live r.ready

def sorted : Keyed.Model Window := fun k r =>
  Keyed.decides r.policy r.mem (Slices.OrderTest.args r.view) (IndexedSort.Sorted k.order r.view.read r.view.n)
def ordered := Keyed.make (rs := rs) (ty := ty) "Slices.OrderTest.run" input
  "bit iff the window is nondecreasing by key" "total" frame sorted fun p q => do
    let g ← Slices.OrderTest.inspect rs p q ty
    return Keyed.worker g.witness.declared fun r => Keyed.decision (Slices.OrderTest.run g r.live)

def same : Keyed.Model Pattern := fun k r =>
  Keyed.decides r.policy r.mem (Slices.Ends.args r.view r.pattern) (Slices.Equal.Same k r.view r.pattern)
def sameKeys := Keyed.make (rs := rs) (ty := ty) "Slices.Equal.Same" input
  "bit iff lengths agree and corresponding structural keys agree" "total" frame same fun p q => do
    let g ← Slices.Equal.inspect rs p q ty
    return Keyed.worker g.edge.witness.declared fun r => Keyed.decision (Slices.Equal.run g r.live r.valid)

def matchesEdge (side : Edge) : Keyed.Model Pattern := fun k r =>
  Keyed.decides r.policy r.mem (Slices.Ends.args r.view r.pattern) (side.Matches k r.view r.pattern)
def checkEdge (side : Edge) := Keyed.make (rs := rs) (ty := ty) "Slices.Edge.Matches" input
  "bit iff the pattern fits and every key agrees at the requested end" "total" frame (matchesEdge side) fun p q => do
    let g ← Slices.Ends.test? side rs p q ty
    return Keyed.worker g.worker.witness.declared fun r => Keyed.decision (g.run r.live r.valid)

def remainder (side : Edge) : Keyed.Model Pattern := fun k r =>
  ⟨Slices.Ends.args r.view r.pattern none,r.mem,r.policy,fun ok out mem =>
    (ok = true ↔ side.Matches k r.view r.pattern) ∧
    out = Slices.Ends.args r.view r.pattern (Slices.Strip.result r.view r.pattern side ok) ∧ mem = r.mem⟩
def strip (side : Edge) := Keyed.make (rs := rs) (ty := ty) "Slices.Strip.Strips" input
  "return the remaining window on a matching pattern" "mismatch leaves the output empty" frame
  (remainder side) fun p q => do
    let g ← Slices.Ends.remove? side rs p q ty
    return Keyed.worker g.worker.edge.witness.declared fun r => by
      obtain ⟨n,b,run_,yes⟩ := g.run (m := r.mem) (pol := r.policy) r.live r.valid
      exact ⟨n,b,_,r.mem,run_,yes,rfl,rfl⟩

def position (side : Slices.Bounds.Side) : Keyed.Model Query := fun k r =>
  ⟨Slices.Contains.args r.view r.needle none,r.mem,r.policy,fun ok out mem =>
    ∃ i, ok = true ∧ out = Slices.Contains.args r.view r.needle (IndexedSort.reg i) ∧
      mem = r.mem ∧ Slices.Bounds.Answer side k r.view r.needle i⟩
def bound (side : Slices.Bounds.Side) := Keyed.make (rs := rs) (ty := ty) "Slices.Bounds.Answer" input
  (match side with
   | .lower => "index in [0, length], separating keys < needle from keys ≥ needle on sorted input"
   | .upper => "index in [0, length], separating keys ≤ needle from keys > needle on sorted input")
  "total" frame (position side) fun p q => do
    let g ← Slices.Bounds.named? side rs p q ty
    return Keyed.worker g.worker.witness.declared fun r => by
      obtain ⟨n,i,run_,ans⟩ := g.run (m := r.mem) (pol := r.policy) r.live r.ready
      exact ⟨n,true,_,r.mem,run_,i,rfl,rfl,rfl,ans⟩

def lookup : Keyed.Model Query := fun k r =>
  ⟨Slices.Binary.args r.view r.needle none none,r.mem,r.policy,fun ok out mem =>
    ∃ i b, ok = true ∧
      out = Slices.Binary.args r.view r.needle (IndexedSort.reg i) (Reference.Library.word (StructuralKeys.bit b)) ∧
      mem = r.mem ∧ Slices.Binary.Answer k r.view r.needle i b⟩
def binary := Keyed.make (rs := rs) (ty := ty) "Slices.Binary.Answer" input
  "lower bound and match bit, first equal key or insertion index on sorted input" "total" frame lookup fun p q => do
    let g ← Slices.Binary.inspect rs p q ty
    return Keyed.worker g.bound.worker.witness.declared fun r => by
      obtain ⟨n,i,b,run_,ans⟩ := Slices.Binary.run (m := r.mem) (pol := r.policy) g r.live r.ready
      exact ⟨n,true,_,r.mem,run_,i,b,rfl,rfl,rfl,ans⟩

def vectorModel (op : VectorSearch.Operation) : Keyed.Model VectorSearch.Query := fun _ r =>
  ⟨op.args r none none,r.mem,r.policy,op.post r⟩
def vector (op : VectorSearch.Operation) := Keyed.make (rs:=rs) (ty:=ty) "VectorSearch.Operation.post"
  "Shared vector, half-open window and query with the declared ordering key"
  (match op with
   | .bound .lower => "Absolute lower bound within the sorted window"
   | .bound .upper => "Absolute upper bound within the sorted window"
   | .binary => "Absolute first equal index or insertion index, with match bit, within the sorted window")
  "Refuses reversed or out-of-range endpoints" "Preserves the vector, endpoints, query and memory"
  (vectorModel op) fun p q => do
    let g ← VectorSearch.inspect rs p q ty op
    return Keyed.worker g.slice.declared (VectorSearch.run g)

open VectorSearch.Compare in
def comparison : Keyed.Model VectorSearch.Compare.Input := fun _ r =>
  ⟨args r none,r.mem,r.policy,post r⟩
open VectorSearch.Compare in
def compareAt := Keyed.make (rs:=rs) (ty:=ty) "VectorSearch.Compare.post"
  "A shared vector of residents with declared structural keys and two word indices"
  "Returns 0, 1 or 2 when the first key is less, equal or greater"
  "Refuses if either index is out of bounds" "Retains the vector, indices and memory"
  comparison fun p q => do
    let g ← inspect rs p q ty
    return Keyed.worker g.witness.declared (run g)

structure Words where
  left : View
  right : View
  a : Slices.WordEquality.Words left
  b : Slices.WordEquality.Words right
  mem : Memory
  policy : RunPolicy
def Words.spec (r : Words) :=
  Keyed.decides r.policy r.mem (Slices.WordEquality.args r.left r.right)
    (Slices.WordEquality.region r.left = Slices.WordEquality.region r.right)
def equal := relation "Slices.WordEquality.region" "two windows of words"
  "bit iff both windows contain the same sequence" "total" frame Words.spec fun _ q => do
    let g ← Reference.Library.body? q Slices.WordEquality.code 1
    return ⟨fun r => Keyed.decision (Slices.WordEquality.run g.down r.a r.b)⟩

def registry : Registry
  | "slice_equal",[t] => some (sameKeys rs t)
  | "slice_contains",[t] => some (member rs t)
  | "slice_find",[t] => some (firstIndex rs t)
  | "slice_is_sorted",[t] => some (ordered rs t)
  | "slice_starts_with",[t] => some (checkEdge rs t .front)
  | "slice_ends_with",[t] => some (checkEdge rs t .back)
  | "slice_strip_prefix",[t] => some (strip rs t .front)
  | "slice_strip_suffix",[t] => some (strip rs t .back)
  | "slice_lower_bound",[t] => some (bound rs t .lower)
  | "slice_upper_bound",[t] => some (bound rs t .upper)
  | "slice_binary_search",[t] => some (binary rs t)
  | "vector_lower_bound",[t] => some (vector rs t (.bound .lower))
  | "vector_upper_bound",[t] => some (vector rs t (.bound .upper))
  | "vector_binary_search",[t] => some (vector rs t .binary)
  | "vector_compare_at",[t] => some (compareAt rs t)
  | "slice_equal_words",[] => some equal
  | _,_ => none
end Catalog.SliceSearch

end ViveProofs.Libraries.Authored
