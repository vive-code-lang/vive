-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Code
import Vive.Core.Reference.Library.PackedKey.Suffix.Align

namespace Vive.Core.Reference.Library.BytePool.Digest
open PackedKey Machine
variable {p : Checked} {q : CheckedProc} (c : Body q code 34) (r : Query)

theorem load (s : Slots) (i : Nat) (inside : i+8≤r.len)
    (src : liveAt s 0=.ok (.byteView r.view)) (arg : readArg s a=.ok i.toUInt64) :
    runOp r.policy s r.mem (.byteLoad dst 0 a .u64le)=.ok ⟨true,s.set! dst (word (chunk r i)),r.mem⟩ := by
  rw [←chunk_read]
  exact Suffix.read r _ s i inside src arg

private theorem fits : count r<UInt64.size := by
  have lt : r.len<UInt64.size := r.sized
  unfold count;omega

include c in
private theorem more (i : Nat) (lt : i<count r) (k : Stroke)
    (next : ∀ k,goal p r n ⟨q,44,row r (i+1) (state r (i+1)) k⟩) :
    goal p r (n+10) ⟨q,44,row r i (state r i) k⟩ := by
  let key := state r i
  let high := (key.toNat * factor.toNat / 2^64).toUInt64
  let low := key * factor
  let a := {k with pos:=word (8*i).toUInt64}
  let b := {a with cell:=word (chunk r (8*i))}
  let d := {b with high:=word high}
  let e := {d with low:=word low}
  let z := {e with product:=word (low ^^^ high)}
  let f := row r i key
  let t := row r i (state r (i+1)) z
  let u := row r (i+1) (state r (i+1)) z
  have room : 8*i+8≤r.len := by unfold count at lt; omega
  have size : i≤2305843009213693951 := by have h : r.len<2^64:=r.sized;omega
  have small := Nat.lt_trans lt (fits r)
  have cmp : runOp r.policy (f k) r.mem (.cmp .lt (.reg 31) (.reg 27))=.ok ⟨true,f k,r.mem⟩ := by
    rw [←decide_eq_true lt,←cmp_lt small (fits r)];rfl
  have bound_ : runOp r.policy (f k) r.mem (.cmp .le (.reg 31) (.lit 2305843009213693951))=.ok ⟨true,f k,r.mem⟩ := by
    rw [←decide_eq_true size,←cmp_le small (by decide)];rfl
  have pos : runOp r.policy (f k) r.mem (.bin .mul 33 (.reg 31) (.lit 8))=.ok ⟨true,f a,r.mem⟩ := by
    unfold a;rw [Nat.mul_comm 8,show (i*8).toUInt64=i.toUInt64*8 from UInt64.ofNat_mul ..];rfl
  have cell : runOp r.policy (f a) r.mem (.byteLoad 32 0 (.reg 33) .u64le)=.ok ⟨true,f b,r.mem⟩ :=
    load r _ _ room rfl rfl
  have inc : runOp r.policy t r.mem (.bin .add 31 (.reg 31) (.lit 1))=.ok ⟨true,u,r.mem⟩ := by
    unfold u row;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add ..];rfl
  let run_ := run p r.policy q r.mem
  refine (next z).before ?_
  calc
    _ = run_ (n+9) 45 (f k) := step (c.site 44) cmp
    _ = run_ (n+8) 46 (f k) := step (c.site 45) bound_
    _ = run_ (n+7) 47 (f a) := step (c.site 46) pos
    _ = run_ (n+6) 48 (f b) := step (c.site 47) cell
    _ = run_ (n+5) 49 (f d) := step (ok:=true) (c.site 48) rfl
    _ = run_ (n+4) 50 (f e) := step (ok:=true) (c.site 49) rfl
    _ = run_ (n+3) 51 (f z) := step (ok:=true) (c.site 50) rfl
    _ = run_ (n+2) 52 t := step (ok:=true) (c.site 51) rfl
    _ = run_ (n+1) 53 u := step (c.site 52) inc
    _ = _ := jump (c.site 53)

include c in
theorem loop (long : 8≤r.len) (left : Nat) (h : i+left=count r) (k : Stroke) :
    goal p r (3+10*left) ⟨q,44,row r i (state r i) k⟩ := by
  induction left generalizing i k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    let f := row r (count r) (state r (count r)) k
    have cmp : runOp r.policy f r.mem (.cmp .lt (.reg 31) (.reg 27))=.ok ⟨false,f,r.mem⟩ := by
      rw [←decide_eq_false (Nat.lt_irrefl (count r)),←cmp_lt (fits r) (fits r)];rfl
    unfold goal out hash; rw [if_neg (Nat.not_lt.mpr long)]
    let dst := f.set! 1 (word (state r (count r)))
    refine ⟨dst,?_,rfl⟩
    calc
      _ = run p r.policy q r.mem 2 54 f := step (c.site 44) cmp
      _ = run p r.policy q r.mem 1 55 dst := step (ok:=true) (c.site 54) rfl
      _ = _ := ret (c.site 55)
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more c r i (by omega) k (ih (by omega))

end Vive.Core.Reference.Library.BytePool.Digest
