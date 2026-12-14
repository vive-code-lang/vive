-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Code

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
variable {p : Checked} {q : CheckedProc} (c : Body q (code name) 37) (x : Live) (k : Stroke)

def lastRow (x : Live) (k : Stroke) (i : Nat) (a : End) := row x x.part.group (x.carry i) k a

include c in
theorem pack (a : End) :
    goal p x 2 ⟨q,49,lastRow x k x.part.width a⟩ := by
  let v := some (ContentKey.stored (x.val.result x.property))
  let z := row x x.part.group none k a v
  have finish : runOp x.part.policy (lastRow x k x.part.width a) x.part.mem (.pack 3 [39,40])=
      .ok ⟨true,z,x.part.mem⟩ := by
    have data : x.carry x.part.width=some (.owner x.owner x.part.words.toArray) := by
      unfold Live.carry Query.carry Query.width;rw [x.part.done]
    have size : x.part.len.toUInt64=x.val.count := UInt64.ofNat_toNat
    have stored : v=some (.record [.owner x.owner x.part.words.toArray,.word x.val.count]) := by
      change some (.record [.owner x.owner x.part.words.toArray,.word x.part.len.toUInt64] : Value) = _
      rw [size]
    unfold z lastRow
    rw [data,stored];rfl
  exact ⟨z,(step (c.site 49) finish).trans (ret (c.site 50)),rfl⟩

def header (x : Live) : End := {rem_:=word x.part.rem.toUInt64,length:=word x.part.len.toUInt64}
def finalRow (x : Live) (k : Stroke) (z : Suffix.State) :=
  lastRow x k x.part.group {header x with extra:=z,last:=word (x.part.packet x.part.group)}

include c in
theorem store (z : Suffix.State) (e : x.part.width=x.part.group+1) :
    goal p x 6 ⟨q,46,finalRow x k z⟩ := by
  let r := x.part
  let a := {header x with extra:=z,last:=word (r.packet r.group)}
  let b := {a with len:=word r.len.toUInt64}
  let d := {b with closed:=true}
  let f := {d with slot:=word r.group.toUInt64,rest:=word r.rem.toUInt64}
  let src (t : End) := lastRow x k r.group t
  have len : runOp r.policy (src a) r.mem (.len 36 4)=.ok ⟨true,src b,r.mem⟩ := rfl
  have end_ : runOp r.policy (src b) r.mem (.endLoans [4])=.ok ⟨true,src d,r.mem⟩ := rfl
  have div : runOp r.policy (src d) r.mem (.divmod 37 38 (.reg 36) (.lit 8))=.ok ⟨true,src f,r.mem⟩ := by
    unfold f;rw [←r.div,←r.mod];rfl
  have put : runOp r.policy (src f) r.mem (.store 39 (.reg 37) (.reg 15))=
      .ok ⟨true,lastRow x k x.part.width f,r.mem⟩ := by
    rw [e]
    exact r.store x.owner (i:=r.group) (show x.part.group<x.part.width by omega) (src f) rfl rfl rfl
  exact Returns.before (pack (p:=p) c x k f) ((step (c.site 46) len).trans
    ((step (c.site 64) end_).trans ((step (c.site 47) div).trans (step (c.site 48) put))))

end Vive.Core.Reference.Library.PackedKey.From
