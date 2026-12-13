-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Append.Loop
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reserve

namespace Vive.Core.Reference.Library.ByteCopy.Append
open Machine
variable {p : Checked} {q : CheckedProc}
abbrev Reserved := fun r : Request => r.spec true

private theorem Shape.preflight (h : Shape q true) (r : Request) :
    Library.run p r.policy q r.mem (fuel+5) 0 (entrySlots q (r.args r.cap r.live)) =
      Library.run p r.policy q r.mem fuel (if r.fits then 5 else 14) (ready true r) := by
  let initial := fun (width cap len : Option Value) => r.args r.cap r.live ++ #[width,cap,len,none,none,none,none,none]
  let f := initial none none none
  let a := initial (word r.n.toUInt64) none none
  let b := initial (word r.n.toUInt64) (word r.cap.toUInt64) none
  let c := initial (word r.n.toUInt64) (word r.cap.toUInt64) (word r.live.size.toUInt64)
  let s := ready true r
  have src : runOp r.policy f r.mem (.len 2 1) = .ok ⟨true,a,r.mem⟩ := rfl
  have cap : runOp r.policy a r.mem (.capacity 3 0) = .ok ⟨true,b,r.mem⟩ := rfl
  have old : runOp r.policy b r.mem (.len 4 0) = .ok ⟨true,c,r.mem⟩ := rfl
  have minus : runOp r.policy c r.mem (.bin .sub 5 (.reg 3) (.reg 4)) = .ok ⟨true,s,r.mem⟩ := by
    unfold s ready slots
    rw [←word_sub r.bound.1]
    rfl
  have fit : runOp r.policy s r.mem (.cmp .le (.reg 2) (.reg 5)) = .ok ⟨r.fits,s,r.mem⟩ := by
    have ⟨lo,hi⟩ := r.bound
    have test : IR.Cmp.le.eval r.n.toUInt64 (r.cap-r.live.size).toUInt64 = r.fits := by
      rw [cmp_le r.sized (show r.cap-r.live.size<2^64 by omega)]
      unfold Request.fits
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Request.n]; omega
    rw [←test]; rfl
  rw [entry_vacant_locals h.vacant]
  change Library.run _ _ _ _ _ _ f = _
  rw [step (h.site 0) src,if_pos rfl,step (h.site 1) cap,if_pos rfl,step (h.site 2) old,if_pos rfl,
    step (h.site 3) minus,if_pos rfl,step (h.site 4) fit]

theorem Shape.reserved (h : Shape q true) (r : Request) :
    (r.spec true).runs p q (9+6*(r.spec true).units) := by
  change Returns p r.policy (9 + 6*(if r.fits then r.n else 0))
    (Machine.frame q (r.args r.cap r.live)) r.mem r.fits (r.args r.cap (if r.fits then r.items r.n else r.live)) r.mem
  cases ok : r.fits
  · have before_ := h.preflight (p:=p) (fuel:=1) r
    simp only [ok,Bool.false_eq_true,↓reduceIte] at before_ ⊢
    have done : Returns p r.policy 1 ⟨q,14,ready true r⟩ r.mem false (r.args r.cap r.live) r.mem :=
      ⟨_,ret (h.site 14),rfl⟩
    exact (done.before before_).extend (by omega)
  · have before_ := h.preflight (p:=p) (fuel:=6*r.n+4) r
    simp only [ok,↓reduceIte] at before_ ⊢
    have result := h.run (p:=p) (r:=r) ok
    exact (result.before before_).extend (by omega)

def reserved? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Reserved p q) := do
  let b ← body? q (prelude true "" ++ loop true) (index true)
  return ⟨⟨9,6⟩,Shape.reserved b.down⟩
open BufferRepeat.Resize (Reserve provider?)
abbrev Ordinary := fun r : Request => r.spec false
structure Grows (p : Checked) (q : CheckedProc) where
  capacity : Worker p (Adapter.Implementation Reserve p)
  body : Shape q false capacity.name

private def args (r : Request) (cap : Nat) : Slots :=
  #[some (.buffer cap r.live),word r.n.toUInt64]

theorem Grows.executes (h : Grows p q) (r : Request) :
    (r.spec false).runs p q (h.capacity.cert.cost.fixed+6+6*(r.spec false).units) := by
  let grant := r.room false
  let f := r.args r.cap r.live ++ #[none,none,none,none,none]
  let s := f.set! 2 (word r.n.toUInt64)
  have len : runOp r.policy f r.mem (.len 2 1) = .ok ⟨true,s,r.mem⟩ := rfl
  have site : q.code[1]? = some (.step (.call h.capacity.name [] [0,2] []) 2 11) := h.body.site 1
  have pass : ([0,2].map fun i => s[i]!).toArray = args r r.cap := rfl
  have receipt : Returns p r.policy h.capacity.cert.cost.fixed (Machine.frame h.capacity.proc (args r r.cap))
      r.mem grant.ok (args r grant.cap) grant.mem := by
    have c := h.capacity.cert.executes r.reserve
    simp only [Reserve,Collection.Capacity.spec,Collection.Capacity.Request.call,Adapter.Call.runs,
      Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero] at c
    exact c
  let outcome := r.spec false
  have rest : Returns p r.policy (6*outcome.units+4) ⟨q,if grant.ok then 2 else 11,ready false r⟩ grant.mem
      outcome.ok outcome.out grant.mem := by
    cases ok : (r.room false).ok <;>
      simp only [grant,outcome,Request.spec,ok,Bool.false_eq_true,↓reduceIte]
    · exact ⟨_,ret (h.body.site 11),rfl⟩
    · exact h.body.run ok
  have result := h.capacity.call site pass receipt (Nat.le_refl 2) rfl rest
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant]
  exact (result.before (step (h.body.site 0) len)).extend (by unfold outcome; omega)

def ordinary? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Ordinary p q) := do
  let w ← Worker.find? p q 1 (provider? p)
  let b ← body? q (prelude false w.name ++ loop false) (index false)
  let h : Grows p q := ⟨w,b.down⟩
  return ⟨⟨w.cert.cost.fixed+6,6⟩,h.executes⟩
end Vive.Core.Reference.Library.ByteCopy.Append
