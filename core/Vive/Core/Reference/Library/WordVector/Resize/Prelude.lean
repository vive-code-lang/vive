-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Resize.Model
import Vive.Core.Reference.Library.WordVector.Cursor.Truncate
import Vive.Core.Reference.Library.WordVector.Capacity.Reader

/-! The prelude either returns directly, calls truncate, or reserves
    the additional words. A failed reserve exits before the fill loop. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize
open Adapter

inductive Mark where | target | value | len | count
  deriving DecidableEq
inductive State where | original | reserved | shorter | extended
  deriving DecidableEq
abbrev Frame := Template Mark State
abbrev Slot := Symbol Mark State
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)
abbrev Input := Sample classify
def env (x : Input s) : Env Mark State where
  scalar
    | .target => x.val.a | .value => x.val.b | .len => x.val.vec.len.toUInt64 | .count => (count x.val).toUInt64
  object
    | .original => x.val.vec.owner | .reserved => (allot x.val).vec.owner
    | .shorter => (shorter x.val).owner | .extended => (extended x.val).owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (allot x.val).mem
  units := work x.val

def Change.growing (s : Change) := s = .grow ∨ s = .denied
instance (s : Change) : Decidable s.growing := inferInstanceAs (Decidable (_ ∨ _))

theorem Input.growing (x : Input s) : x.val.vec.len < target x.val ↔ s.growing := by
  have h := x.property
  unfold classify at h
  unfold Change.growing
  split at h <;> split at h <;> subst s <;> simp_all

theorem Input.granted (x : Input s) (h : s.growing) : (allot x.val).ok = decide (s = .grow) := by
  have cls := x.property
  simp only [classify,x.growing.mpr h,↓reduceIte] at cls
  cases ok : (allot x.val).ok <;> rw [ok] at cls <;> subst s <;> rfl

private theorem less (x : Input s) : IR.Cmp.lt.eval x.val.vec.len.toUInt64 x.val.a = decide s.growing := by
  have eq : x.val.vec.len < x.val.a.toNat ↔ s.growing := x.growing
  simpa [eq] using cmp_lt x.val.valid.length x.val.a.toNat_lt

private theorem same_ (x : Input s) : IR.Cmp.eq.eval x.val.vec.len.toUInt64 x.val.a = decide (s = .same) := by
  have cls := x.property
  have eq : x.val.vec.len = target x.val ↔ s = .same := by
    unfold classify at cls
    split at cls <;> split at cls <;> subst s <;> simp_all <;> omega
  apply Bool.eq_iff_iff.mpr
  simpa [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.val.valid.length,target] using eq

private theorem additional (x : Input s) (h : s.growing) :
    IR.Bin.sub.eval x.val.a x.val.vec.len.toUInt64 = (count x.val).toUInt64 := by
  simpa [IR.Bin.eval,target,count] using word_sub (Nat.le_of_lt (x.growing.mpr h))

private def resizeDown (v : State) : Frame := #[.object v,reg .target]
private def resizeUp (v : State) : Frame := #[.object v,reg .count]
private def truncate (c : Cursor.Truncate.Certificate proc) :
    Summary (env (s := .truncate)) p (entry env proc (resizeDown .original)) 0 :=
  ⟨true,resizeDown .shorter,0,⟨4,3⟩,false,fun x => by
    have ng : ¬x.val.vec.len < target x.val := by rw [x.growing]; decide
    have run := c.truncate (p := p) (policy := x.val.policy) (m := x.val.mem) x.val.vec x.val.a
    have units : (env x).units = x.val.vec.len-x.val.a.toNat := if_neg ng
    dsimp only
    rw [units,Cost.bound,Nat.add_comm]
    exact run,by intro n; contradiction⟩

private def reserve (c : Capacity.Worker p proc .reserve) (h : s.growing) :
    Summary (env (s := s)) p (entry env proc (resizeUp .original)) 0 :=
  ⟨decide (s = .grow),resizeUp .reserved,1,⟨c.cost.fixed,0⟩,false,fun x => by
    rw [←x.granted h]
    have run := c.executes (ask x.val)
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact run,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (s : Change) :
    Summarize (env (s := s)) p := fun proc f m => do
  if h : m = 0 ∧ f = resizeUp .original ∧ s.growing then
    let c ← Capacity.worker? p proc .reserve
    return h.1 ▸ h.2.1 ▸ reserve c h.2.2
  if h : m = 0 ∧ f = resizeDown .original ∧ s = .truncate then
    let c ← Cursor.Truncate.certify? proc
    return h.1 ▸ h.2.1 ▸ h.2.2 ▸ truncate c.down
  none

def initialReader [DecidableEq Instr] (p : Checked) (s : Change) : Reader (env (s := s)) p where
  worker := worker p s
  compare op a b := match op,a,b with
    | .lt,.ref .len,.ref .target => some ⟨decide s.growing,less⟩
    | .eq,.ref .len,.ref .target => some ⟨decide (s = .same),same_⟩
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .target,.ref .len => if h : s.growing then some ⟨.ref .count,fun x => additional x h⟩ else none
    | _,_,_ => none
  primitive op f m := match op with
    | .len dst src =>
      if h : f.object? src = some .original then
        some ⟨true,f.set! dst (reg .len),m,fun x => by
          have a : Buffer.Holds ((env x).slots f) src x.val.vec := .inl ((env x).held h)
          dsimp only; rw [a.len_op,Env.put]; rfl⟩ else none
    | _ => none

end Resize

end Vive.Core.Reference.Library.WordVector
