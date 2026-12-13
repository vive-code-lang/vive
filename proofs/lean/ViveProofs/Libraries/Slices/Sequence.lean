-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import Vive.Core.Reference.Library.Collection.Reader
import Vive.Core.Reference.Library.Collection.Laws.Sequence

/-! Use the checked collection decision tree for reads and splits.
    Interpret its inputs as a window in the original backing array. -/

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

def Publishes (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (args : Option α → Slots) (item : Option α) :=
  ∃ cost, Returns p pol cost (Machine.frame q (args none)) m item.isSome (args item) m

def Item.args (v : View) (out : Option Value) := #[v.slot,out]
def Item.indexed (v : View) (i : Nat) (out : Option Value) := #[v.slot,reg i,out]

namespace Split

abbrev Parts := Value × Value

def pair (v : View) (out : Option Parts) := #[v.slot,out.map Prod.fst,out.map Prod.snd]

def args (v : View) (i : Nat) (out : Option Parts) := #[v.slot,reg i,out.map Prod.fst,out.map Prod.snd]

def middle (v : View) (i : Nat) := if i ≤ v.n then some (v.range 0 i,v.range i (v.n-i)) else none

def head (v : View) := if 0 < v.n then some (Value.reference (v.read 0),v.range 1 (v.n-1)) else none

def tail (v : View) := if 0 < v.n then some (Value.reference (v.read (v.n-1)),v.range 0 (v.n-1)) else none

end Split

open Collection
open Collection.Laws (observed)
open Collection.Sequence (view root loans)
open StructuralKeys (bit)
variable {v : View} {pol : RunPolicy} {m : Memory} {i j lo hi : Nat}

private def input (v : View) (pol : RunPolicy) (m : Memory) (i : Nat) :=
  ({policy := pol, mem := m, scalar := fun _ => i.toUInt64} : Input).bind view v.elements

private theorem size : view.len (input v pol m i) = v.n := by
  simp [input, Source.len, Store.len, view, View.size]

private theorem dense : Laws.dense view := rfl

private theorem bounded : Laws.bounded view (input v pol m i) := by
  rw [Laws.bounded, size]
  exact v.sized

private theorem value : Collection.value (input v pol m i) (Sequence.root view) = v.value := by
  change Source.encode view (input v pol m i) = _
  simp [input, Source.encode, Store.raw, Store.slice, view,
    View.elements, Array.toSubarray, v.inside, View.value, View.range]

private theorem item : view.get (input v pol m i) j = if j < v.n then some (v.read j) else none := by
  simp [input, Source.get, Store.get, Store.range, view, View.get]

private theorem descriptor (h : lo ≤ hi) :
    Laws.descriptor view (input v pol m i) lo hi = v.range lo (hi-lo) := by
  simp [input, Laws.descriptor, Source.view, Store.range, view,
    View.elements, Array.toSubarray, v.inside, View.range, Nat.add_assoc, Nat.add_sub_of_le h]

abbrev CheckedRule (c : Collection.Contract) (p : Checked) (q : CheckedProc) :=
  Adapter.Implementation c.spec p q

private def result (pol : RunPolicy) (m : Memory) (args : Option α → Slots) (out : Option α) : Adapter.Call :=
  ⟨args none,m,pol,0,out.isSome,args out,m⟩

private theorem publish (g : CheckedRule c p q)
    (eq : c.spec r = result pol m slots out) : Publishes p pol q m slots out := by
  have run := g.executes r
  rw [eq] at run
  exact ⟨_,run⟩

private theorem input_fields :
    (input v pol m i).policy = pol ∧ (input v pol m i).mem = m ∧
      (input v pol m i).scalar = fun _ => i.toUInt64 := ⟨rfl, rfl, rfl⟩

attribute [local simp] input_fields result observed interpret fill value

private theorem endpoint : observed (input v pol m i) [root view] 1 (loans (view.get (input v pol m i) j)) =
    result pol m (Item.args v) (v.item? j) := by
  rw [item]
  by_cases ok : j < v.n <;> simp [ok, loans, View.item?, Item.args, ref]

theorem Item.first (g : CheckedRule (Sequence.first view) p q) :
    Publishes p pol q m (Item.args v) (v.item? 0) :=
  publish (r := input v pol m 0) g (by rw [Sequence.first_exact, endpoint])

theorem Item.last (g : CheckedRule (Sequence.last view) p q) :
    Publishes p pol q m (Item.args v) (v.item? (v.n-1)) :=
  publish (r := input v pol m 0) g (by rw [Sequence.last_exact dense bounded, size, endpoint])

theorem Item.get (g : CheckedRule (Sequence.atIndex view) p q) (h : i < UInt64.size) :
    Publishes p pol q m (Item.indexed v i) (v.item? i) := by
  refine publish (r := input v pol m i) g ?_
  rw [Sequence.at_exact, item]
  by_cases ok : i < v.n <;>
    simp [ok, UInt64.toNat_ofNat_of_lt' h, loans, View.item?, Item.indexed, Sequence.pos, reg, word, ref]

theorem Item.empty (g : CheckedRule (Sequence.isEmpty [root view] (Collection.length view)) p q) :
    Decides p pol q m (Item.args v) (v.n = 0) := by
  let b := decide (v.n = 0)
  have out : Publishes p pol q m (Item.args v) (word (bit b)) := by
    refine publish (r := input v pol m 0) g ?_
    unfold Sequence.isEmpty
    rw [Laws.read]
    simp [Adapter.Diagram.eval, Laws.atLength _ _ bounded, size, Collection.yes]
    by_cases zero : v.n = 0 <;> simp [zero, b, bit, Item.args, word] <;> rfl
  obtain ⟨fuel,ran⟩ := out
  exact ⟨fuel,b,ran,by simp [b]⟩

theorem Split.split (g : CheckedRule (Sequence.splitAt view) p q) (h : i < UInt64.size) :
    Publishes p pol q m (Split.args v i) (Split.middle v i) := by
  refine publish (r := input v pol m i) g ?_
  rw [Sequence.split_exact dense bounded, size,
    show Collection.index (input v pol m i) Sequence.mid = i from UInt64.toNat_ofNat_of_lt' h]
  by_cases ok : i ≤ v.n <;> simp [ok, descriptor, Split.args, Split.middle, Sequence.mid, reg, word]

theorem Split.first (g : CheckedRule (Sequence.splitFirst view) p q) :
    Publishes p pol q m (Split.pair v) (Split.head v) := by
  refine publish (r := input v pol m 0) g ?_
  rw [Sequence.splitFirst_exact dense bounded, size, item]
  have le : 1 ≤ v.n ↔ 0 < v.n := by omega
  by_cases ok : 0 < v.n <;> simp [ok, le, descriptor, Split.pair, Split.head]

theorem Split.last (g : CheckedRule (Sequence.splitLast view) p q) :
    Publishes p pol q m (Split.pair v) (Split.tail v) := by
  refine publish (r := input v pol m 0) g ?_
  rw [Sequence.splitLast_exact dense bounded, size, item]
  have last : v.n - 1 < v.n ↔ 0 < v.n := by omega
  by_cases ok : 0 < v.n <;> simp [ok, last, descriptor, Split.pair, Split.tail]

end ViveProofs.Libraries.Slices
