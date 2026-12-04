-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Issue

/-! A growth request charges only the extension. A shrinking buffer
    obtains its target capacity before releasing its former backing,
    and both no-op paths preserve the allocation ledger. -/
namespace Vive.Core.Reference.Library.Collection

namespace Issue
variable {c : Contract} {b : Branch c}

private theorem overwrite (h : liveAt slots i = .ok v) : slots.set! i (some v) = slots := by
  have field : slots[i]?=some (some v) := by
    cases f : slots[i]? with
    | none => simp [liveAt,f] at h
    | some w => cases w <;> simp_all [liveAt]
  obtain ⟨lt,at_⟩ := Array.getElem?_eq_some_iff.mp field
  simp [←at_,Array.set!_eq_setIfInBounds,Array.setIfInBounds,lt]
def growable : Form → Bool | .buffer | .owner | .sparse | .octetBuffer => true | _ => false
private theorem array {d : Store k} (h : growable k) :
    (Store.raw d).growth=some (Store.cap d,Demand.extend d) := by
  cases k <;> first | contradiction | rfl

private theorem reserve (r : Input) (s : Source) (grow : growable s.kind)
    (value : liveAt slots i=.ok (s.encode r)) (arg : readArg slots a=.ok (evaluate r n)) :
    runOp r.policy slots m (.reserve i a)=.ok (perform (.grow s n) r m slots i) := by
  have growth : (s.encode r).growth=some (s.cap r,Demand.extend (r.store s)) := array grow
  have same : slots.set! i (some (Store.raw (r.store s)))=slots := overwrite value
  simp only [runOp,value,growth,arg,perform,Demand.ask,Demand.alloc,Demand.build,Demand.grown,
    Demand.paid,Demand.relinquish,Demand.creates,Nat.add_zero,Nat.sub_zero,Source.cap,index,
    bind,Except.bind,pure,Except.pure]
  by_cases le : (evaluate r n).toNat≤Store.cap (r.store s)
  · simp only [le,↓reduceIte,Nat.sub_eq_zero_of_le le,same,Reference.request]; rfl
  · simp only [le,↓reduceIte]
    cases (Reference.request r.policy m ((evaluate r n).toNat-Store.cap (r.store s))).fst <;> rfl

private theorem buffer (d : Store k) (kind : k.erased=.buffer) :
    ∃ xs : Array Value, Store.raw d=.buffer (Store.cap d) xs ∧ Store.len d=xs.size ∧
      ∀ n, Demand.trimmed d n=.buffer (min (Store.cap d) (max xs.size n)) xs := by
  cases k <;> try contradiction
  all_goals exact ⟨_,rfl,rfl,fun _ => rfl⟩

private theorem trim (r : Input) (s : Source) (kind : s.kind.erased=Form.buffer)
    (value : liveAt slots i=.ok (s.encode r)) (arg : readArg slots a=.ok (evaluate r n)) :
    runOp r.policy slots m (.shrinkTo i a)=.ok (perform (.shrink s n) r m slots i) := by
  obtain ⟨xs,v,extent,shrink⟩ := buffer (r.store s) kind
  rw [Source.encode,v] at value
  let d := (Store.cap (r.store s),xs)
  let target := max d.2.size (evaluate r n).toNat
  have read : readBuffer slots i=.ok d := by rw [readBuffer,value]; rfl
  have same : slots.set! i (some (.buffer d.1 d.2))=slots := overwrite value
  simp only [runOp,read,arg,perform,Demand.ask,Demand.alloc,Demand.build,shrink,
    Demand.paid,Demand.relinquish,Demand.creates,Source.len,Source.cap,extent,index,Nat.add_zero,
    bind,Except.bind,pure,Except.pure]
  by_cases le : d.1 ≤ target
  · unfold target d at *
    simp only [le,↓reduceIte,Nat.min_eq_left le,Nat.sub_zero,same,Reference.request]; rfl
  · have gt := Nat.le_of_lt (Nat.lt_of_not_ge le)
    unfold target d at *
    simp only [le,↓reduceIte,Nat.min_eq_right gt]
    cases (Reference.request r.policy m (max xs.size (evaluate r n).toNat)).fst <;> rfl

private theorem located (x : Given b) (l : Located f i) (h : l.shared=false) :
    liveAt ((world b x).slots f) i=.ok (l.source.encode x.val) := by rw [l.live,h]; rfl
def reserve? (b : Branch c) (i : Nat) (a : Arg) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) (.reserve i a) f m) := do
  let l ← locate? f i
  if g : growable l.source.kind ∧ l.shared=false then
    let ⟨v,h⟩ ← Adapter.Reader.number f a
    inspect? b (.grow l.source (Adapter.Formula.get v)) _ i f m
      (fun x _ => reserve x.val l.source g.1 (located x l g.2) (wordValue x h))
  else none
def shrink? (b : Branch c) (i : Nat) (a : Arg) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) (.shrinkTo i a) f m) := do
  let l ← locate? f i
  if g : l.source.kind.erased=.buffer ∧ l.shared=false then
    let ⟨v,h⟩ ← Adapter.Reader.number f a
    inspect? b (.shrink l.source (Adapter.Formula.get v)) _ i f m
      (fun x _ => trim x.val l.source g.1 (located x l g.2) (wordValue x h))
  else none
end Issue

end Vive.Core.Reference.Library.Collection
