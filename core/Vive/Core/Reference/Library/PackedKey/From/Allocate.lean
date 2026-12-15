-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Start

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
variable {p : Checked} {q : CheckedProc} (w : Worker p (fun z => PLift (Body z Extent.code 3)))
  (c : Body q (code w.name) 33)

def output (x : Input) (h : x.valid) :=
  x.args (if x.request.allowed then some (ContentKey.stored (x.result h)) else none)

include c
private theorem create (x : Input) (h : x.valid) :
    Returns p x.r.policy (40+7*(x.count.toNat/8)) ⟨q,2,measured x none⟩
      x.r.mem x.request.allowed (output x h) x.memory := by
  let data := some x.request.fresh.data.owner
  have next : Returns p x.r.policy (39+7*(x.count.toNat/8))
      ⟨q,if x.request.allowed then 3 else 53,measured x (if x.request.allowed then data else none)⟩
      x.memory x.request.allowed (output x h) x.memory := by
    unfold output
    cases x.request.allowed with
    | true => exact prepare c ⟨x,h⟩
    | false =>
      have end_ : runOp x.r.policy (measured x none) x.memory (.endLoans [4])=
          .ok ⟨true,start x none (word x.request.groups.toUInt64),x.memory⟩ := rfl
      have no : Returns p x.r.policy 2 ⟨q,53,measured x none⟩ x.memory false (x.args none) x.memory :=
        ⟨_,(step (c.site 53) end_).trans (ret (c.site 52)),rfl⟩
      exact no.extend (by omega)
  exact (next.before (step (c.site 2) (Zero.allocate x.request (measured x) rfl rfl))).extend (by omega)

theorem allocate (x : Input) (h : x.valid) :
    Returns p x.r.policy (46+7*(x.count.toNat/8)) ⟨q,1,start x (Bytes.view x.window)⟩
      x.r.mem x.request.allowed (output x h) x.memory := by
  let f := start x (Bytes.view x.window)
  have sub := Extent.rounded (p:=p) (pol:=x.r.policy) (m:=x.r.mem) w.cert.down x.count.toNat x.count.toNat_lt
  unfold Extent.args at sub
  rw [show x.count.toNat.toUInt64=x.count from UInt64.ofNat_toNat] at sub
  have ans := w.call (s:=f) (c.site 1) rfl sub (Nat.le_refl _) rfl (create w c x h)
  exact ans.extend (by omega)

end Vive.Core.Reference.Library.PackedKey.From
