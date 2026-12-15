-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Start

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
variable {p : Checked} {q : CheckedProc} (w : Worker p (Adapter.Implementation Zero.spec p))
  (c : Body q (code w.name) 33)

def after (x : Input) := start x (Bytes.view x.window) (if x.request.allowed then made x else none)
def output (x : Input) (h : x.valid) :=
  x.args (if x.request.allowed then some (ContentKey.stored (x.result h)) else none)

include c
private theorem respond (x : Input) (h : x.valid) :
    Returns p x.r.policy (40+7*(x.count.toNat/8)) ⟨q,if x.request.allowed then 2 else 54,after x⟩
      x.memory x.request.allowed (output x h) x.memory := by
  unfold after output
  cases x.request.allowed with
  | true => exact prepare c ⟨x,h⟩
  | false =>
    have end_ : runOp x.r.policy (start x (Bytes.view x.window)) x.memory (.endLoans [4])=
        .ok ⟨true,start x,x.memory⟩ := rfl
    have no : Returns p x.r.policy 2 ⟨q,54,start x (Bytes.view x.window)⟩ x.memory false (x.args none) x.memory :=
      ⟨_,(step (c.site 54) end_).trans (ret (c.site 53)),rfl⟩
    exact no.extend (by omega)

theorem allocate (x : Input) (h : x.valid) :
    Returns p x.r.policy (w.cert.cost.fixed+41+7*(x.count.toNat/8)) ⟨q,1,start x (Bytes.view x.window)⟩
      x.r.mem x.request.allowed (output x h) x.memory := by
  let f := start x (Bytes.view x.window)
  let args := x.request.args none
  let out := x.request.args (if x.request.allowed then made x else none)
  have sub : Returns p x.r.policy w.cert.cost.fixed (frame w.proc args) x.r.mem x.request.allowed out x.memory :=
    w.cert.executes x.request
  have pass : ([2,5].map (f[·]!)).toArray=args := rfl
  have receive : restoreArgs f [2,5] out=after x := by
    apply Array.toList_inj.mp
    simp only [restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
      Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
    rfl
  have ans := w.call (c.site 1) pass sub (Nat.le_refl _) receive (respond w c x h)
  exact ans.extend (by omega)

end Vive.Core.Reference.Library.PackedKey.From
