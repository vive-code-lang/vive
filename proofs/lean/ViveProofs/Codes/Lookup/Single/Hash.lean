-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Steps

/-! Follow both hash computations with the sampled positions and
    refusals of the checked worker. -/
namespace ViveProofs.Codes.Lookup.Single
open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Single (factor)

variable (k : Kernel p q) (a : Input)

theorem Kernel.rebase {patch : Locals → Locals} (next : ∀ t, Ends k a pc (patch t) value)
    (saved : slots a (patch s) = slots a s) : Ends k a pc s value := by
  have h := next s
  unfold Ends at h
  rw [saved] at h
  exact h

theorem Kernel.require (site : q.code[pc]? = some (.step op yes 47)) (cond : Prop) [Decidable cond]
    (check : runOp a.policy (slots a s) a.mem op = .ok ⟨decide cond,slots a s,a.mem⟩)
    (miss : ¬cond → value = none) (hit : cond → Ends k a yes s value) : Ends k a pc s value := by
  refine k.test site (decide cond) check ?_
  by_cases h : cond
  · simpa [h] using hit h
  · rw [miss h]; simpa [h] using (k.refuse (s := s) (a := a))

def selected (s : Locals) (n last d : UInt64) := ((s.put 2 n).put 3 last).put 33 d
def candidate (s : Locals) (n row : UInt64) := (s.put 2 n).put 34 row

theorem Kernel.directory
    (miss : k.toLayout.select? a.data = none → value = none)
    (hit : ∀ d, k.toLayout.select? a.data = some d → ∀ vars,
      Ends k a 12 (selected vars a.n (k.toLayout.last a.n) d) value)
    (s : Locals) : Ends k a 0 s value := by
  let t := k.toLayout
  let n := a.n
  let last := t.last n
  have size : a.data.length.toUInt64 = n := by simp [n,Input.data]
  change t.select? a.data = none → _ at miss
  refine k.write (k.form.site 0) 2 n rfl ?_
  refine k.require a (k.form.site 1) (t.minLen ≤ n) rfl ?_ ?_
  · intro short; apply miss; unfold Layout.select?; rw [size]; simp [guard,short]
  intro low
  refine k.require a (k.form.site 2) (n ≤ t.maxLen) rfl ?_ ?_
  · intro long; apply miss; unfold Layout.select?; rw [size]; simp [guard,low,long]
  intro high
  refine k.write (k.form.site 3) 3 last rfl ?_
  refine k.write (k.form.site 4) 16 (last >>> 1) rfl ?_
  have route : t.select? a.data = (read a.data (last >>> 1) t.window).bind
      (fun x => t.selectors.words[(t.bucket n x).toNat]?) := by
    unfold Layout.select?; rw [size]; simp [guard,low,high,last]
  refine k.window (k.form.site 5) (last >>> 1) rfl (fun _ => rfl) ?_ ?_
  rotate_left
  · intro stop; apply miss; rw [route,stop]; rfl
  intro x got
  rw [got] at route
  let i := t.bucket n x
  refine k.write (k.form.site 6) 4 (n+x) rfl ?_
  refine k.write (k.form.site 7) 17 ((n+x)*t.factor) rfl ?_
  refine k.write (k.form.site 8) 5 i rfl ?_
  refine k.write (k.form.site 9) 33 i rfl ?_
  refine k.access t.selectors (k.form.site 10) i rfl (fun _ => rfl) ?_ (fun stop => miss (route.trans stop))
  intro d have_
  refine k.write (k.form.site 11) 6 d rfl ?_
  exact k.rebase a (hit d (route.trans have_)) rfl

theorem Kernel.lookup (salt : UInt64)
    (miss : k.toLayout.probe? a.data salt = none → value = none)
    (hit : ∀ row, k.toLayout.probe? a.data salt = some row → ∀ vars,
      Ends k a 30 (candidate vars a.n row) value)
    (s : Locals) : Ends k a 12 (selected s a.n (k.toLayout.last a.n) salt) value := by
  let t := k.toLayout
  let n := a.n
  let last := t.last n
  let x := left last salt
  let y := right last salt
  refine k.write (k.form.site 12) 18 (salt &&& 15) rfl ?_
  refine k.write (k.form.site 13) 19 (last * (salt &&& 15)) rfl ?_
  refine k.write (k.form.site 14) 7 x rfl ?_
  refine k.write (k.form.site 15) 20 (salt >>> 4) rfl ?_
  refine k.write (k.form.site 16) 21 (last * (salt >>> 4)) rfl ?_
  refine k.write (k.form.site 17) 22 ((last * (salt >>> 4)) >>> 4) rfl ?_
  refine k.write (k.form.site 18) 8 y rfl ?_
  have size : a.data.length.toUInt64 = n := by simp [n,Input.data]
  have route : t.probe? a.data salt = (read a.data x t.window).bind
      (fun l => (read a.data y t.window).bind (fun r => t.rows.words[(t.index n salt l r).toNat]?)) := by
    unfold Layout.probe?; rw [size]; simp [x,y,last]
  change t.probe? a.data salt = none → _ at miss
  refine k.window (k.form.site 19) x rfl (fun _ => rfl) ?_ ?_
  rotate_left
  · intro stop; apply miss; rw [route,stop]; rfl
  intro l getL
  rw [getL] at route
  refine k.window (k.form.site 20) y rfl (fun _ => rfl) ?_ ?_
  rotate_left
  · intro stop; apply miss; rw [route,stop]; rfl
  intro r getR
  rw [getR] at route
  let v := l + 211*r + n + salt
  let idx := t.index n salt l r
  refine k.write (k.form.site 21) 25 (211*r) rfl ?_
  refine k.write (k.form.site 22) 26 (l+211*r) rfl ?_
  refine k.write (k.form.site 23) 27 (l+211*r+n) rfl ?_
  refine k.write (k.form.site 24) 9 v rfl ?_
  refine k.write (k.form.site 25) 28 (v*t.factor) rfl ?_
  refine k.write (k.form.site 26) 10 idx rfl ?_
  refine k.write (k.form.site 27) 34 idx rfl ?_
  refine k.access t.rows (k.form.site 28) idx rfl (fun _ => rfl) ?_ (fun stop => miss (route.trans stop))
  intro row have_
  refine k.write (k.form.site 29) 11 row rfl ?_
  exact k.rebase a (hit row (route.trans have_)) rfl

end ViveProofs.Codes.Lookup.Single
