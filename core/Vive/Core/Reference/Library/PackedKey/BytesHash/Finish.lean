-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesHash.Code

namespace Vive.Core.Reference.Library.PackedKey.BytesHash
open Machine

variable {q : CheckedProc} {p : Checked} (r : Query) (k : Stroke)
def finalRow (r : Query) (k : Stroke) (extra : Suffix.State) (s : UInt64) (last u v : Option Value := none) :=
  row r r.group s k (word r.rem.toUInt64) (word r.len.toUInt64) last u v extra

private theorem finish (c : Body q (code a no) 34) (extra : Suffix.State) (last : Option Value) :
    goal p r 11 ⟨q,50,finalRow r k extra (r.state r.width) last⟩ := by
  let s := r.state r.width
  let f := Digest.update s r.len.toUInt64
  let x := f >>> 30
  let y := (f ^^^ x) * 13787848793156543929
  let z := y >>> 27
  let t := (y ^^^ z) * 10723151780598845931
  let m := t >>> 31
  let run_ (n pc : Nat) (u v : Option Value) := run p r.policy q r.mem n pc (finalRow r k extra f last u v)
  unfold goal out
  rw [Query.finish]
  refine ⟨finalRow r k extra f last (word (t ^^^ m)) (word m),?_,rfl⟩
  calc
    _ = run p r.policy q r.mem 10 51 (finalRow r k extra (s ^^^ r.len.toUInt64) last) := step (ok:=true) (c.site 50) rfl
    _ = run_ 9 52 none none := step (ok:=true) (c.site 51) rfl
    _ = run_ 8 53 none (word x) := step (ok:=true) (c.site 52) rfl
    _ = run_ 7 54 (word (f ^^^ x)) (word x) := step (ok:=true) (c.site 53) rfl
    _ = run_ 6 55 (word y) (word x) := step (ok:=true) (c.site 54) rfl
    _ = run_ 5 56 (word y) (word z) := step (ok:=true) (c.site 55) rfl
    _ = run_ 4 57 (word (y ^^^ z)) (word z) := step (ok:=true) (c.site 56) rfl
    _ = run_ 3 58 (word t) (word z) := step (ok:=true) (c.site 57) rfl
    _ = run_ 2 59 (word t) (word m) := step (ok:=true) (c.site 58) rfl
    _ = run_ 1 60 (word (t ^^^ m)) (word m) := step (ok:=true) (c.site 59) rfl
    _ = _ := ret (c.site 60)

variable {no : Nat} (c : Body q (code a no) 34)

private def area (r : Query) (k : Stroke) : Suffix.Area r :=
  ⟨.digest,#[none,none,word r.len.toUInt64,word r.width.toUInt64,word (r.state r.group),
    word r.group.toUInt64,word r.len.toUInt64,word r.rem.toUInt64,k.prev,word r.group.toUInt64,k.value,k.offset]⟩

include c in
private theorem foldLast (h : r.rem≠0) (extra : Suffix.State) :
    Suffix.Runs p r q (area r k) 13 29 (word (r.packet r.group)) extra (out r) := by
  let x := r.packet r.group
  let s := r.state r.group
  let f (v : UInt64) := finalRow r k extra v (word x)
  have more : r.width=r.group+1 := by rw [r.split,if_neg h]
  have e : r.state r.width=Digest.update s x := by rw [more,r.next _ (by omega)]
  have xor_ : runOp r.policy (f s) r.mem (.bin .xor 5 (.reg 5) (.reg 15))=.ok ⟨true,f (s ^^^ x),r.mem⟩ := rfl
  have mul : runOp r.policy (f (s ^^^ x)) r.mem (.bin .mul 5 (.reg 5) (.lit 1099511628211))=
      .ok ⟨true,f (r.state r.width),r.mem⟩ := by rw [e];rfl
  have end_ : Returns p r.policy 11 ⟨q,50,f (r.state r.width)⟩ r.mem true (out r) r.mem := finish r k c extra _
  exact end_.before ((step (c.site 48) xor_).trans (step (c.site 49) mul))

include c in
theorem tail (k : Stroke) :
    goal p r 41 ⟨q,16,row r r.group (r.state r.group) k⟩ := by
  let s := r.state r.group
  let low := row r r.group s k
  let mid := row r r.group s k none (word r.len.toUInt64)
  let high := finalRow r k {} s
  have len : runOp r.policy low r.mem (.len 14 0)=.ok ⟨true,mid,r.mem⟩ := rfl
  have mask : runOp r.policy mid r.mem (.bin .band 13 (.reg 14) (.lit 7))=.ok ⟨true,high,r.mem⟩ := by
    unfold high finalRow Query.rem
    rw [←Extent.tailSize _ r.sized];rfl
  have test : runOp r.policy high r.mem (.cmp .eq (.reg 13) (.lit 0))=
      .ok ⟨r.rem.toUInt64==0,high,r.mem⟩ := rfl
  have next : Returns p r.policy 38 ⟨q,if r.rem.toUInt64==0 then 50 else 19,high⟩ r.mem true (out r) r.mem := by
    by_cases h : r.rem=0
    · have e : r.width=r.group := by rw [r.split,if_pos h];rfl
      have dst : Returns p r.policy 11 ⟨q,50,finalRow r k {} (r.state r.width)⟩ r.mem true (out r) r.mem := finish r k c {} none
      rw [e] at dst
      rw [h];exact dst.extend (by omega)
    · rw [beq_eq_false_iff_ne.mpr (r.nonzero h)]
      exact Suffix.reads (area r k) (bound c) h (foldLast r k c h)
  exact next.before ((step (c.site 16) len).trans ((step (c.site 17) mask).trans (step (c.site 18) test)))

end Vive.Core.Reference.Library.PackedKey.BytesHash
