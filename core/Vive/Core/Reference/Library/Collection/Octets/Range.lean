-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Octets.Resident
import Vive.Core.Reference.Library.Collection.Load

/-! Resolve an octet load against the original view or an opened
    part. Both the parent and the field have independent bounds. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octets

open Adapter (Formula)
structure Location where
  source : Source
  bounds : Option (Scalar × Scalar)
def Location.first (l : Location) := (l.bounds.map Prod.fst).getD 0
def Location.size (l : Location) (r : Input) := l.bounds.elim (l.source.len r) fun p => index r p.2
def Location.term (l : Location) := l.bounds.elim (store l.source) fun z => part l.source z.1 z.2
def Location.question (l : Location) (i : Scalar) (layout : ByteLayout) : Question :=
  match l.bounds with
  | none => .fits l.source i (Load.width layout)
  | some (_,n) => .field i layout n
theorem Location.fits (l : Location) (r : Input) (i : Scalar) (layout : ByteLayout) :
    Question.test r (l.question i layout) = decide (index r i + layout.bytes≤l.size r) := by
  rcases l with ⟨s,_|⟨a,n⟩⟩
  · simp [question,Question.test,Load.width_exact,size]
  · rfl
structure Here (loc : Location) (r : Input) : Prop where
  typed : loc.source.kind.octets
  bounds : index r loc.first+loc.size r ≤ (loc.source.view r).size
  view : value r loc.term = area (loc.source.view r) (index r loc.first) (loc.size r)
private theorem full (r : Input) (h : s.kind=.octetSlice) : Here ⟨s,none⟩ r := by
  rcases s with ⟨k,id⟩; cases h
  let view := (r.store ⟨.octetSlice,id⟩).val
  exact ⟨rfl,Nat.zero_add view.size ▸ Nat.le_refl view.size,(whole view).symm⟩

variable {c : Contract} {b : Branch c}
def Location.valid? (l : Location) (b : Branch c) : Option (PLift (∀ x : Given b,Here l x.val)) :=
  match l with
  | ⟨s,none⟩ => if h : s.kind=.octetSlice then some ⟨fun x => full x.val h⟩ else none
  | ⟨s,some (a,n)⟩ => do
    if t : s.kind.octets then
      let ⟨true,fact⟩ ← ask b (.range s a n) | none
      return ⟨fun x => ⟨t,of_decide_eq_true (fact x),rfl⟩⟩
    none
def find? (f : Frame) (i : Nat) : Option {l : Location // f.slot i=some l.term} :=
  match f.slot i with
  | some (.atom (.source s)) => some ⟨⟨s,none⟩,rfl⟩
  | some (.atom (.part s a n)) => some ⟨⟨s,some (a,n)⟩,rfl⟩
  | _ => none
def out (where_ : Location) (i : Scalar) (l : ByteLayout) (f : Frame) (dst : Nat) (ok : Bool) :=
  if ok then f.set! dst (.word (.ref (read where_.source where_.first i l))) else f
private theorem loaded (x : Given b) (where_ : Location) {f : Frame} (slot : f.slot src=some where_.term)
    (ok : Here where_ x.val) (idx : readArg ((world b x).slots f) pos=.ok (evaluate x.val i))
    (room : Question.test x.val (where_.question i l)=yes_) :
    runOp pol ((world b x).slots f) m (.octetLoad dst src pos l)=
      .ok ⟨yes_,(world b x).slots (out where_ i l f dst yes_),m⟩ := by
  have live : liveAt ((world b x).slots f) src=.ok (area (where_.source.view x.val) (index x.val where_.first) (where_.size x.val)) := by
    rw [Adapter.Structured.live (symbols b x) slot,valued,ok.view]
  rw [packed (Store.initialized ok.typed) ok.bounds live idx]
  rw [Location.fits] at room
  unfold index at room
  cases yes_
  · rw [if_neg (of_decide_eq_false room)]; rfl
  · rw [if_pos (of_decide_eq_true room),out,if_pos rfl,Adapter.Env.put]; rfl
def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .borrowCell dst src a => fetch? b dst src a f m
  | .octetLoad dst src a l => do
    let ⟨loc,slot⟩ ← find? f src
    let valid ← loc.valid? b
    let ⟨pos,w⟩ ← Adapter.Reader.number f a
    let i := Formula.get pos
    let ⟨yes_,t⟩ ← ask b (loc.question i l)
    return ⟨yes_,out loc i l f dst yes_,m,fun x => loaded x loc slot (valid.down x) (wordValue x w) (t x)⟩
  | _ => none
end Octets

end Vive.Core.Reference.Library.Collection
