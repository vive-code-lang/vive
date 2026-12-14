-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Loop

namespace Vive.Core.Reference.Library.BytePool.Digest
open PackedKey Machine
variable {p : Checked} {q : CheckedProc} (c : Body q code 34) (r : Query)

private def setup (r : Query) (key last_ index size before scale copy : Option Value := none) : Slots :=
  ([Bytes.view r.view,none,word r.len.toUInt64,none,key] ++ List.replicate 20 none ++
    [last_,index,size,before,scale,copy,none,none,none,none,none]).toArray

include c in
theorem leading (long : 8≤r.len) :
    goal p r (11+10*count r) ⟨q,36,start r⟩ := by
  let o := word (r.len-8).toUInt64
  let v := word (chunk r (r.len-8))
  let key := word (state r 0)
  let u := word (r.len-1).toUInt64
  let m := word (count r).toUInt64
  let a := setup r none none o
  let b := setup r none v o
  let d := setup r key v o
  let e := setup r key v o none u
  let f := setup r key v o m u
  let g := setup r key v o m u (word factor)
  let h := setup r key v o m u (word factor) m
  have off : runOp r.policy (start r) r.mem (.bin .sub 26 (.reg 2) (.lit 8))=.ok ⟨true,a,r.mem⟩ := by
    unfold a o;rw [show (r.len-8).toUInt64=r.len.toUInt64-8 from UInt64.ofNat_sub long];rfl
  have last_ : runOp r.policy a r.mem (.byteLoad 25 0 (.reg 26) .u64le)=.ok ⟨true,b,r.mem⟩ :=
    load r _ (r.len-8) (by omega) rfl rfl
  have sub : runOp r.policy d r.mem (.bin .sub 28 (.reg 2) (.lit 1))=.ok ⟨true,e,r.mem⟩ := by
    unfold e u;rw [show (r.len-1).toUInt64=r.len.toUInt64-1 from UInt64.ofNat_sub (by omega)];rfl
  have shr : runOp r.policy e r.mem (.bin .shr 27 (.reg 28) (.lit 3))=.ok ⟨true,f,r.mem⟩ := by
    have lt : r.len<2^64 := r.sized
    unfold f m count;rw [←Extent.groups (r.len-1) (by omega)];rfl
  let n := 3+10*count r
  let run_ := run p r.policy q r.mem
  have rest := loop (p:=p) c r long (count r) (Nat.zero_add _) {}
  rw [show 11+10*count r=n+8 by unfold n;omega]
  refine rest.before ?_
  calc
    _ = run_ (n+7) 37 a := step (c.site 36) off
    _ = run_ (n+6) 38 b := step (c.site 37) last_
    _ = run_ (n+5) 39 d := step (ok:=true) (c.site 38) rfl
    _ = run_ (n+4) 40 e := step (c.site 39) sub
    _ = run_ (n+3) 41 f := step (c.site 40) shr
    _ = run_ (n+2) 42 g := step (ok:=true) (c.site 41) rfl
    _ = run_ (n+1) 43 h := step (ok:=true) (c.site 42) rfl
    _ = _ := step (ok:=true) (c.site 43) rfl

end Vive.Core.Reference.Library.BytePool.Digest
