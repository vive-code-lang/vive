-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.State
import Vive.Core.Reference.Library.Collection.Window

/-! Specialize the shared source path reader to the first element of a borrowed word slice. Structural loads, projections, record assembly and loans use the ordinary checked adapter rules. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

namespace Probe
private def step (f : Cells) (dst : Nat) (b : Bool) := if b then f.set! dst loan else f

private theorem first_ {f : Cells} (x : Sample k (some b)) (h : f.object? i = some (.atom .weights)) (dst : Nat) :
    runOp policy ((env k (some b) x).slots f) m (.borrowCell dst i (.lit 0)) =
      .ok ⟨b,(env k (some b) x).slots (step f dst b),m⟩ := by
  let s := slice k x.val.packet
  let e := env k (some b) x
  have read : liveAt (e.slots f) i = .ok (data s) := e.held h
  have access := Collection.borrow (k := .slice) (share := false) (d := mapped s) (policy := policy)
    (dst := dst) (m := m) (a := .lit 0) (w := 0) (by decide) read rfl
  change runOp policy _ _ _ = Collection.borrowed _ _ _ ((mapped s)[0]?) at access
  rw [access,get]
  have test : s[0]?.isSome = b := x.property b rfl
  have got : e.value loan = some (.reference (.word (s[0]?.getD 0))) := rfl
  change Collection.borrowed (e.slots f) m dst (s[0]?.map Value.word) = .ok ⟨b,e.slots (step f dst b),m⟩
  cases next : s[0]? <;> rw [next] at test
  · cases test; rfl
  · cases test
    simp only [Collection.borrowed,Option.map_some,step,Option.isSome,↓reduceIte,Adapter.Env.put,got,next]; rfl

def reader (p : Checked) (k : Kind) (tag : Option Bool) : Adapter.Reader (env k tag) p where
  calculate := fun op a b => match op,a,b with
    | .mul,.ref .key,.ref .first => some ⟨.ref .product,fun _ => rfl⟩
    | .add,.ref .bias,.ref .product => some ⟨.ref .answer,fun _ => rfl⟩
    | _,_,_ => none
  primitive := fun op slots m => match op,tag with
    | .borrowCell dst src (.lit 0),some b =>
      if h : slots.object? src = some (.atom .weights) then
        some ⟨b,step slots dst b,m,fun x => first_ x h dst⟩
      else none
    | other,side => Adapter.structured? (fun x : Sample k side => state x.val) other slots m

end Probe

end Vive.Core.Reference.Library.BorrowedCallback
