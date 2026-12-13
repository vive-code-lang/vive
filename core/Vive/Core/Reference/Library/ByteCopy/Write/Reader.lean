-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Write.Code
import Vive.Core.Reference.Library.ByteCopy.Write.InPlace

namespace Vive.Core.Reference.Library.ByteCopy.Write
open Machine
open Collection.Dense.Batch
variable {p : Checked} {q : CheckedProc}
private theorem restored (r : Request) (xs ys : Array Value) (args : List Nat) (first : 0∈args) :
    restoreArgs (work r xs) args (gatherArgs (work r ys) args) = work r ys := by
  apply Range.restore_gathered (saved:=work r xs) (target:=work r ys) (ids:=args) (by simp [work,slots,Request.args])
  intro i _ away
  have other : 0 ≠ i := fun eq => away (eq ▸ first)
  have changed : work r ys = (work r xs).set! 0 (some (.buffer r.cap ys)) := rfl
  rw [changed,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne other]

theorem Writes.add (h : Writes p q) (r : Request) (big : r.size<r.stop) (yes : r.ok) :
    Returns p r.policy (9+6*r.width+3) ⟨q,7,work r r.prep.prefix_⟩ r.mem true (r.args r.result) r.mem := by
  let w := r.add
  let s := work r r.prep.prefix_
  let t := work r r.result
  obtain ⟨fits,results⟩ := r.growing big yes
  have site : q.code[7]?=some (.step (.call h.append.name [] [0,2] []) 8 13) := h.body.site 7
  have pass : ([0,2].map fun i => s[i]!).toArray = w.args r.cap r.prep.prefix_ := rfl
  have put : Returns p r.policy (9+6*r.width) (Machine.frame h.append.proc (w.args r.cap r.prep.prefix_))
      r.mem true (w.args r.cap r.result) r.mem := by
    have c := Append.Shape.reserved (p:=p) h.append.cert.down r.add
    change Returns _ _ (9+6*(if r.add.fits then r.width else 0)) _ _ r.add.fits
      (w.args r.cap (if r.add.fits then r.add.items r.width else r.prep.prefix_)) _ at c
    simp only [fits,↓reduceIte,results] at c
    exact c
  have rest : Returns p r.policy 2 ⟨q,8,t⟩ r.mem true (r.args r.result) r.mem :=
    ⟨_,(jump (h.body.site 8)).trans (ret (h.body.site 12)),rfl⟩
  exact h.append.call site pass put (Nat.le_refl 2) (restored r r.prep.prefix_ r.result [0,2] (by simp)) rest

theorem Writes.extended (h : Writes p q) (r : Request) (fit : r.stop<2^64) (big : r.size<r.stop) :
    Returns p r.policy (23+8*r.spec.units) ⟨q,6,work r r.live⟩ r.mem r.spec.ok r.spec.out r.mem := by
  let s := work r r.live
  have site : q.code[6]?=some (.step (.call h.prepare.name [] [0,1,3] []) 7 13) := h.body.site 6
  have pass : ([0,1,3].map fun i => s[i]!).toArray=r.prep.args r.live := rfl
  have prep : Returns p r.policy (10+3*(if r.ok then r.size-r.start else 0))
      (Machine.frame h.prepare.proc (r.prep.args r.live)) r.mem r.ok
      (r.prep.args (if r.ok then r.prep.prefix_ else r.live)) r.mem := by
    have c := h.prepare.cert.executes r.prep
    simp only [Adapter.Call.runs,Prepare.Request.spec,Prepare.Request.units,r.prepared fit,
      r.after,show r.prep.mem=r.mem from rfl,ite_self,show r.prep.items.size=r.size from r.extent] at c
    exact c
  cases ok : r.ok <;> simp only [Request.spec,Request.trim,big,ok,Bool.false_eq_true,↓reduceIte] at prep ⊢
  · have tail : Returns p r.policy 1 ⟨q,13,s⟩ r.mem false (r.args r.live) r.mem :=
      ⟨_,ret (h.body.site 13),rfl⟩
    have result := h.prepare.call site pass prep (Nat.le_refl 3) (restored r r.live r.live [0,1,3] (by simp)) tail
    exact result.extend (by omega)
  · have result := h.prepare.call site pass prep (Nat.le_refl 3) (restored r r.live r.prep.prefix_ [0,1,3] (by simp)) (h.add r big ok)
    exact result.extend (by omega)

theorem Writes.executes (h : Writes p q) (r : Request) : r.spec.runs p q (29+8*r.spec.units) := by
  by_cases fit : r.stop<2^64
  · have start (fuel : Nat) := h.start r (fuel:=fuel+3)
    simp only [fit,↓reduceIte] at start
    by_cases big : r.size<r.stop
    · have next := h.select r fit (fuel:=23+8*r.spec.units)
      rw [if_pos big] at next
      exact ((h.extended r fit big).before ((start _).trans next)).extend (by omega)
    · have next := h.select r fit (fuel:=22+8*r.spec.units)
      rw [if_neg big] at next
      exact ((h.inPlace r (Nat.le_of_not_gt big)).before ((start _).trans next)).extend (by omega)
  · have bad : r.ok=false := by
      unfold Request.ok
      have := r.fit
      simp [show ¬ r.stop≤r.cap by omega]
    have start := h.start r (fuel:=1)
    rw [if_neg fit] at start
    have tail : Returns p r.policy 1 ⟨q,13,measured r⟩ r.mem false (r.args r.live) r.mem :=
      ⟨_,ret (h.body.site 13),rfl⟩
    simp only [Request.spec,bad,Bool.false_eq_true,↓reduceIte,Adapter.Call.runs]
    exact (tail.before start).extend (by omega)

def write? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let prep ← Worker.find? p q 6 (Collection.Dense.Batch.Prepare.read? p)
  let add ← Worker.find? p q 7 (fun x => body? x (Append.prelude true "" ++ Append.loop true) (Append.index true))
  let copy ← Worker.find? p q 11 (Transfer.read? p)
  let b ← body? q (code prep.name add.name copy.name) 7
  let h : Writes p q := ⟨prep,add,copy,b.down⟩
  return ⟨⟨29,8⟩,h.executes⟩
end Vive.Core.Reference.Library.ByteCopy.Write
