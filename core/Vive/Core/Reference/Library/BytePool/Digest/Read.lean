-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Start
import Vive.Core.Reference.Library.PackedKey.Suffix.Read
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.BytePool.Digest
open PackedKey Machine
variable {p : Checked} {q : CheckedProc} (c : Body q code 34) (r : Query)

include c in
private theorem smallRead (pos : 0<r.len) (lt : r.len<8) :
    goal p r 27 ⟨q,5,start r⟩ := by
  let a : Suffix.Area r := ⟨.ordinal,#[]⟩
  have rem : r.len%8=r.len := Nat.mod_eq_of_lt lt
  have rest (s : Suffix.State) :
      Suffix.Runs p r q a 2 29 (word (r.packet (r.len/8))) s (out r) := by
    unfold Suffix.Runs out hash
    rw [if_pos lt,Nat.div_eq_of_lt lt]
    let f := a.fill (word (r.packet 0)) s
    let dst := f.set! 1 (word (r.packet 0 ||| r.len.toUInt64))
    have tag_ : runOp r.policy f r.mem (.bin .bor 1 (.reg 4) (.reg 2))=.ok ⟨true,dst,r.mem⟩ := by
      unfold dst f Suffix.Area.fill;rw [rem];rfl
    refine ⟨dst,?_,rfl⟩
    exact (step (c.site 34) tag_).trans (ret (c.site 35))
  have t := Suffix.reads a (bound c) (by omega) rest
  have init : a.fill none {}=start r := by unfold Suffix.Area.fill;rw [rem];rfl
  unfold Suffix.Runs at t;rw [init] at t
  exact t

include c in
private theorem nonempty (pos : 0<r.len) :
    goal p r (28+10*count r) ⟨q,4,start r⟩ := by
  have test : runOp r.policy (start r) r.mem (.cmp .lt (.reg 2) (.lit 8))=
      .ok ⟨decide (r.len<8),start r,r.mem⟩ := by rw [←cmp_lt r.sized (by decide)];rfl
  have next : goal p r (27+10*count r) ⟨q,if decide (r.len<8) then 5 else 36,start r⟩ := by
    by_cases lt : r.len<8
    · rw [decide_eq_true lt]
      exact Returns.extend (smallRead c r pos lt) (by omega)
    · rw [decide_eq_false lt]
      exact Returns.extend (leading c r (by omega)) (by omega)
  rw [show 28+10*count r=27+10*count r+1 by omega]
  exact Returns.before next (step (c.site 4) test)

include c in
private theorem zero (e : r.len=0) : goal p r 2 ⟨q,2,start r⟩ := by
  unfold goal out;rw [empty r e]
  refine ⟨(start r).set! 1 (word 0),?_,rfl⟩
  exact (step (ok:=true) (c.site 2) rfl).trans (ret (c.site 3))

include c in
theorem hashes : goal p r (30+10*count r) (frame q (args r none)) := by
  let vacant := (start r).set! 2 none
  have blank : args r none ++ Array.replicate 34 none=vacant := by
    apply Array.toList_inj.mp;rw [Array.toList_append,Array.toList_replicate];rfl
  have len : runOp r.policy vacant r.mem (.len 2 0)=
      .ok ⟨true,start r,r.mem⟩ := rfl
  have cmp : runOp r.policy (start r) r.mem (.cmp .eq (.reg 2) (.lit 0))=
      .ok ⟨r.len.toUInt64==0,start r,r.mem⟩ := rfl
  have next : goal p r (28+10*count r) ⟨q,if r.len.toUInt64==0 then 2 else 4,start r⟩ := by
    by_cases e : r.len=0
    · rw [e];exact Returns.extend (zero c r e) (by omega)
    · have neq : r.len.toUInt64≠0 := by
        intro eq;have h := congrArg UInt64.toNat eq
        rw [UInt64.toNat_ofNat_of_lt' r.sized] at h
        exact e h
      rw [beq_eq_false_iff_ne.mpr neq]
      exact nonempty c r (by omega)
  rw [show 30+10*count r=28+10*count r+2 by omega,frame,entry_vacant_locals c.vacant,blank]
  exact Returns.before next ((step (c.site 0) len).trans (step (c.site 1) cmp))

def spec (r : Query) : Adapter.Call := ⟨args r none,r.mem,r.policy,count r,true,out r,r.mem⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← body? q code 34
  return ⟨⟨30,10⟩,hashes c.down⟩

end Vive.Core.Reference.Library.BytePool.Digest
