-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Decoding
import Vive.Core.IR.Object.Proof

namespace ViveProofs.Objects


open Vive.Core Reference

variable {i : Nat}

private theorem field {f : α → Option Value} {xs : List α} (read : xs.mapM f = some vs)
    (at_ : xs[i]? = some x) : ∃ v, vs[i]? = some v ∧ f x = some v := by
  induction xs generalizing i vs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,a,more⟩ := Option.bind_eq_some.mp read
    obtain ⟨tail,b,eq⟩ := Option.bind_eq_some.mp more
    cases eq
    cases i with
    | zero => cases at_; exact ⟨v,rfl,a⟩
    | succ i => exact ih (i := i) (vs := tail) b at_

theorem Window.Loaded.field (read : Loaded (.product align fs) x) (site : fs[i]? = some sh) :
    ∃ items v, x = .record items ∧ items[i]? = some v ∧ Loaded sh v := by
  obtain ⟨data,base,h⟩ := read
  rw [readObject.eq_def] at h
  let group := Product.slots align fs
  let take := fun (p : Product.Part fs) => readObject p.1.val data (base+p.2)
  change (group.mapM take).bind (fun items => some (Value.record items)) = some x at h
  obtain ⟨items,full,eq⟩ := Option.bind_eq_some.mp h
  have known := Option.some.inj eq
  have inside := (List.getElem?_eq_some_iff.mp site).1
  have room : i < group.length := by simpa [group,Product.slots,ObjectShape.product_offsets] using inside
  have shape : group[i].1.val = sh := by
    simp [group,Product.slots,List.getElem_zip]
    exact (List.getElem?_eq_some_iff.mp site).2
  obtain ⟨v,slot,val⟩ := ViveProofs.Objects.field full (getElem?_pos group i room)
  exact ⟨items,v,known.symm,slot,data,base+group[i].2,by simpa [take,shape] using val⟩

end ViveProofs.Objects
