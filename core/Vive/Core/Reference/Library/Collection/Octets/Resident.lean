-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! A borrowed resident from typed byte storage contains exactly
    the original octet at the requested index. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octets

open Adapter (Formula)
def read (s : Source) (i j : Scalar) (l : ByteLayout) := compute (.octets s l) i j
def resident (s : Source) (i : Scalar) := read s 0 i .u8
def loan (s : Source) (i : Scalar) := (octet (resident s i)).ref
@[simp] theorem fetched (r : Input) : evaluate r (read s i j l) = field (s.view r) (index r i+index r j) l := rfl
@[simp] theorem octetAt (r : Input) : evaluate r (resident s i)=(at_ (s.view r) (index r i)).toUInt64 := by
  rw [resident,fetched,show index r 0=0 from rfl,Nat.zero_add,single]
theorem got (s : Source) (r : Input) (typed : s.kind.octets) (h : (s.get r i).isSome) :
    s.get r i=some (.octet (at_ (s.view r) i)) := by
  have e : s.get r i=(s.view r)[i]? := by rcases s with ⟨k,_⟩; cases k <;> first | contradiction | rfl
  rw [e] at h ⊢
  have bound : i<(s.view r).size := by
    by_cases big : i<(s.view r).size
    · exact big
    rw [getElem?_neg (s.view r) i big] at h
    contradiction
  exact (Store.initialized (d:=r.store s) typed).at_ bound
variable {c : Contract} {b : Branch c} {f : Frame}
private theorem access (x : Given b) (s : Source) (typed : s.kind.octets)
    (h : Question.test x.val (.has s i)) :
    (world b x).value (loan s i).symbol=(s.get x.val (index x.val i)).map Value.reference := by
  rw [got s x.val typed h]
  change some (Value.reference (.octet (evaluate x.val (resident s i)).toUInt8))=_
  simp
def fetch? (b : Branch c) (dst src : Nat) (a : Arg) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) (.borrowCell dst src a) f m) := do
  let l ← locate? f src
  if h : l.source.kind.octets ∧ borrowable l.source.kind l.shared then
    let ⟨v,arg_⟩ ← Adapter.Reader.number f a
    let i := Formula.get v
    let ⟨true,hit⟩ ← ask b (.has l.source i) | none
    return ⟨true,f.set! dst (loan l.source i).symbol,m,fun x => by
      dsimp only
      rw [borrow h.2 (l.live x) (wordValue x arg_),Adapter.Env.put,access x l.source h.1 (hit x)]
      change borrowed _ _ _ (l.source.get x.val (index x.val i)) = _
      rw [got l.source x.val h.1 (hit x)]; rfl⟩
  none
end Octets

end Vive.Core.Reference.Library.Collection
