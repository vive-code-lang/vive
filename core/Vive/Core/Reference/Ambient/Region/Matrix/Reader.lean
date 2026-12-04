-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Plan

/-!
Read the two loop headers and their back edges from the selected Core code. The inner provider cycle and the outer mutable store each use the positions furnished by their checked preceding path.
-/

namespace Vive.Core.Reference.Ambient.Region.Matrix

variable [DecidableEq Op] [DecidableEq IEEE.Ambient.Formula.Program]

structure Site (q : CheckedProc) (pc : Nat) (op : Op) where
  yes : Nat
  no : Nat
  hit : q.code[pc]? = some (.step op yes no)

def site (q : CheckedProc) (pc : Nat) (op : Op) : Option (Site q pc op) :=
  match hit : q.code[pc]? with
  | some (.step act a b) => if same : act = op then some ⟨a,b,same ▸ hit⟩ else none
  | _ => none

def rows? (d : Map) (p : Checked) (q : CheckedProc) : Option (Prefix d p q) := do
  if sig : d.inner.aligned q ∧ d.inner.args = Map.inputs ∧ d.inner.row = some d.row then
    let route := Region.route d.inner q
    let ⟨head,first⟩ ← route d.inner.bound 0 d.inner.intro [.beginRow d.row]
    let next ← site q head d.test
    let ⟨enter,entry⟩ ← route d.inner.invariant next.yes d.inner.bound [.seed,.init]
    let ⟨loop,from_⟩ ← cycle d.inner p q enter
    let ⟨output,setup⟩ ← route d.values loop.done d.inner.invariant d.locate
    let stored ← site q output d.store
    let ⟨back,again⟩ ← route d.advanced stored.yes d.record [.clearSum,.advanceRow d.row]
    if returnTo : back = head then
      return ⟨loop,sig.1,sig.2.1,sig.2.2,head,next.yes,next.no,output,stored.yes,stored.no,
        first,next.hit,from_.symm ▸ entry,setup,stored.hit,returnTo ▸ again⟩
    none
  else none

def certify (d : Map) (p : Checked) (q : CheckedProc) : Option (Code d p q) := do
  let r ← rows? d p q
  let ⟨ret,complete⟩ ← Region.route d.inner q d.done r.no d.inner.bound [.alias 4 2 false]
  match last : q.code[ret]? with
  | some (.ret true) => return ⟨r,ret,complete,last⟩
  | _ => none

end Vive.Core.Reference.Ambient.Region.Matrix
