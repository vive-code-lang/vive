-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Progress
import Vive.Core.Reference.Library.PackedKey.Set.Link

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter
open SetProbe (Phase)

private def hash (arg : Slot) := #[view,arg]
private def cmp (arg : Slot) := #[ref .item,view,arg]
private def match_ (x : Input (.visit b)) : BytesMatch.Input :=
  ⟨x.val.scan.item,x.val.req.r,by
    have here := SetProbe.Cursor.resident x.property.1
    unfold SetProbe.Cursor.item
    rw [x.val.origin] at here ⊢
    exact x.val.req.keySize here⟩
private theorem vote (x : Input (.visit b)) : (match_ x).value=if b then 1 else 0 := by
  have e := x.property.2
  unfold SetProbe.Query.accept at e
  change ContentKey.same x.val.scan.item x.val.scan.r.key=b at e
  rw [x.val.origin] at e
  unfold BytesMatch.Input.value
  rw [show (match_ x).same=b from e]

variable [DecidableEq Instr]

private def read (p : Checked) (k : Phase) : Summarize (world k) p := match k with
  | .enter => fun q f m => do
    if h : f=hash .vacant then
      let c ← BytesHash.certify? p q
      return ⟨true,hash (reg .hash),m,c.cost,false,fun x => by
        rw [h]
        exact Returns.extend (c.executes x.val.req.r) (c.cost.mono x.val.req.price),by intro bad;contradiction⟩
    none
  | .visit b => fun q f m => do
    if h : f=cmp .vacant then
      let c ← BytesMatch.certify? p q
      let n := if b then 1 else 0
      return ⟨true,cmp (.word (.lit n)),m,c.cost,false,fun x => by
        rw [h]
        have e := c.executes (match_ x)
        simp only [Call.runs,BytesMatch.spec,BytesMatch.out,vote] at e
        exact e.extend (c.cost.mono x.val.req.price),by intro bad;contradiction⟩
    link? p (.visit b) q f m
  | k => link? p k

private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  worker := read p k
  primitive := structured? (env k)
  calculate op a b := match op,a,b with
    | .band,.ref .hash,.ref .mask => some ⟨.ref .home,fun _ => UInt64.ofNat_toNat.symm⟩
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun x => by
        subst n
        change WordSet.mask x.val.req.t.cap+1=(WordSet.dirs x.val.req.t.cap).toUInt64
        simp [WordSet.mask]⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .next,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

def checker (p : Checked) : Flow.Flexible scheme p :=
  ⟨SetProbe.phases,SetProbe.covers,reader p,sound⟩
end Vive.Core.Reference.Library.PackedKey.Set
