-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Word
import Vive.Core.Reference.Library.Bytes.Edit.Kernel

/-! The SDK uses a single field for exactly eight bytes. Both
    branches preserve the caller's descriptor and byte argument. -/
namespace Vive.Core.Reference.Library.Bytes.Fill.Worker

open Edit.Loop (repeatByte)

private theorem times (b : UInt8) (n : Nat) :
    Endian.pack (fun _ => b) n = b.toNat * Endian.pack (fun _ => 1) n := by
  induction n with
  | zero => simp [Endian.pack]
  | succ n ih =>
    change b.toNat+256*Endian.pack (fun _ => b) n = b.toNat*(1+256*Endian.pack (fun _ => 1) n)
    rw [ih,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

private theorem number (b : UInt8) (c : UInt64) (eq : c.toNat = Endian.pack (fun _ => 1) 8) :
    (b.toUInt64*c).toNat = Endian.pack (fun _ => b) 8 := by
  rw [UInt64.toNat_mul,UInt8.toNat_toUInt64,eq,←times]
  exact Nat.mod_eq_of_lt (Endian.bounded _ 8)

private theorem read (x : UInt64) (b : UInt8) (eq : x.toNat = Endian.pack (fun _ => b) 8) (hit : i<8) :
    fieldByte .u64le x i = b := by
  change (x >>> (Endian.bits i).toUInt64).toUInt8 = b
  rw [Endian.high _ hit]
  change (Endian.quotient x i).toUInt64.toUInt8 = b
  have h := Endian.unpack (fun _ => b) hit
  rw [←eq] at h
  simpa [Endian.quotient,Endian.digit] using h

theorem lane_repeat (b : UInt8) (hit : i<8) : fieldByte .u64le (repeatByte b) i = b :=
  read _ _ (number b 0x0101010101010101 (by decide)) hit

private theorem packed (r : Edit.Request) (size : r.v.length=8) :
    RepeatedStores.writeField r.v r.m 0 (repeatByte r.b) .u64le = Edit.final .fill r := by
  apply Edited.unique _ (Edit.edited .fill r)
  have valid := r.valid.nonempty (i:=0) (by omega)
  apply ((Edited.same r.v r.m).field valid (by change 0+8 ≤ _;omega) r.external _).agrees
  intro i hi
  change (if 0≤i ∧ i<8 then fieldByte .u64le (repeatByte r.b) (i-0) else byte r.m r.v i) = r.b
  rw [if_pos (by omega),Nat.sub_zero,lane_repeat _ (by omega)]

open Adapter
open Edit (Request)
open Edit.Loop (Frame Key num)

def args (r : Request) : Slots := #[view r.v,word r.b.toUInt64]
def spec (r : Request) : Call := ⟨args r,r.m,r.policy,r.v.length,true,args r,Edit.final .fill r⟩
private abbrev Cases (packed : Bool) := {r : Request // decide (r.v.length=8)=packed}
private def env (d : Cases flag) : Env Key Unit := { Edit.Loop.world (Edit.Loop.enter .fill d.val #[]) with
  memory := fun i => if i=0 then d.val.m else Edit.final .fill d.val }
private def fields : Frame := #[.object (),num .given]

private def reader (p : Checked) (flag : Bool) : Reader (env (flag:=flag)) p where
  compare f a b := match f,a,b with
    | .eq,.ref .size,.lit 8 => some ⟨flag,fun d => by
        change (d.val.v.length.toUInt64 == 8) = flag
        refine Eq.trans ?_ d.property
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' d.val.size]; rfl⟩
    | _,_,_ => none
  calculate f a b := match f,a,b with
    | .mul,.ref .given,.lit 0x0101010101010101 => some ⟨.ref .repeated,fun _ => rfl⟩
    | _,_,_ => none
  primitive op s m := match flag,op,m with
    | _,.len ..,_ => s.length? () .size fun x => ⟨x.val.v.length,rfl,rfl⟩
    | true,.byteStore i a b .u64le,0 =>
      if h : s.object? i=some () ∧ s.number? a=some (.lit 0) ∧ s.number? b=some (.ref .repeated) then
        some ⟨true,s,1,fun d => by
          have size := of_decide_eq_true d.property
          have src : readByteView ((env d).slots s) i=.ok d.val.v := by rw [readByteView,(env d).held h.1];rfl
          have at_ : readArg ((env d).slots s) a=.ok 0 := (env d).arg h.2.1
          have value : readArg ((env d).slots s) b=.ok (repeatByte d.val.b) := (env d).arg h.2.2
          have fits : repeatByte d.val.b ≤ ByteLayout.u64le.maxValue := by
            rw [UInt64.le_iff_toNat_le];change _ ≤ 2^64-1;have := UInt64.toNat_lt (repeatByte d.val.b);omega
          change runOp d.val.policy _ d.val.m _ = .ok ⟨true,_,Edit.final .fill d.val⟩
          rw [RepeatedStores.run_store_field src at_ value (by change 8 ≤ _;omega) fits d.val.external,
            UInt64.toNat_zero,packed d.val size]⟩
      else none
    | _,_,_ => none

private def scalar? (p : Checked) (proc : CheckedProc) (pc low high : Nat) :
    Option (Implementation (fun x : Cases false => spec x.val) p proc) := do
  let pre ← (reader p false).prelude? proc pc fields
  let sweep ← Edit.Loop.sweep? p proc .fill pc low high pre.out ⟨fields,args,fun _ => rfl⟩
  let begin ← pre.land? sweep.initial
  return ⟨⟨begin.cost.fixed+sweep.cost.fixed,sweep.cost.rate⟩,fun r => by
    obtain ⟨saved,go⟩ := begin.reaches r
    simp only [Call.runs,spec,Cost.bound,Nat.add_assoc]
    exact go (sweep.runs r.val saved)⟩

def read? (p : Checked) (proc : CheckedProc) : Option (Implementation spec p proc) := do
  let fast ← (reader p true).check proc fields fields true (final:=1)
  for pc in [:proc.code.size] do
    if let some (lo,hi) := Edit.Loop.iterators proc.code[pc]! then
      if let some slow := scalar? p proc pc lo hi then
        return ⟨fast.cost.join slow.cost,fun r => by
          cases flag : decide (r.v.length=8) with
          | true =>
            have ran := fast.executes ⟨r,flag⟩
            change Returns p r.policy fast.cost.fixed (Machine.frame proc (args r)) r.m true (args r) (Edit.final .fill r) at ran
            exact ran.extend (Nat.le_trans (Nat.le_add_right ..) (Cost.left fast.cost slow.cost r.v.length))
          | false => exact (slow.executes ⟨r,flag⟩).extend (Cost.right ..)⟩
  none
end Vive.Core.Reference.Library.Bytes.Fill.Worker
