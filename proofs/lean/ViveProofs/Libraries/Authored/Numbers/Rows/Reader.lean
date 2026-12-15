-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Guard
import ViveProofs.Libraries.Authored.Numbers.Rows.Effects
import Vive.Compiler.Correspondence.Equality

/-! At every loop header the first i conversions are
    complete. The remaining count decreases by one, and the
    selected scalar computation is total on the loaded bits. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

variable {f : Format} {p : Checked} {q : CheckedProc} (b : Reader f p q) {r : Windows} {i : Nat} {t : Scratch}
def price := b.scalar.cert.cost.fixed+10
local notation "m" => r.image f i
local notation "final_" => r.image f (r.count f)
local notation "go" => run p r.policy q
include b
private theorem readyToCall (ok : r.ready f) (h : i<r.count f) :
    go m (n+6) 10 (r.form f i t)=go m n 16 (r.target f i none) := by
  rw [step (b.body.site 10) (test (Nat.le_of_lt h)),decide_eq_true h,if_pos rfl,step (b.body.site 11) select_,if_pos rfl,
    step (b.body.site 12) (source h),if_pos rfl,step (b.body.site 13) (fetched ok h),if_pos rfl,
    step (b.body.site 14) (dest h),if_pos rfl]
  exact step (b.body.site 15) clear_
private theorem returned (ok : r.ready f) (h : i<r.count f) :
    go m (n+3) 17 (r.stored f i)=go (r.image f (i+1)) n 10 (r.form f (i+1) (r.done f i)) := by
  rw [step (b.body.site 17) (wrote ok h),if_pos rfl,step (b.body.site 18) bump,if_pos rfl]
  exact jump (b.body.site 19)
omit b in
private theorem resume :
    restoreArgs (r.target f i none) [11,14] (f.scalar (r.call f i)).out=r.stored f i := by
  simp [restoreArgs,moveArgs,Windows.target,Windows.stored,Windows.form,Array.set!_eq_setIfInBounds,
    Format.scalar,one,Numbers.call,Windows.call,Windows.done,Windows.read,Windows.wrote,Windows.convert,result]
private theorem more (ok : r.ready f) (h : i<r.count f)
    (rest : Returns p r.policy n ⟨q,10,r.form f (i+1) (r.done f i)⟩ (r.image f (i+1)) true r.args final_) :
    Returns p r.policy (n+price b) ⟨q,10,r.form f i t⟩ m true r.args final_ := by
  let req := r.call f i
  have pass : ([11,14].map fun j => (r.target f i none)[j]!).toArray=(f.scalar req).args := rfl
  have done := b.scalar.call (b.body.site 16) pass (b.scalar.cert.executes req) (Nat.le_refl 2) resume
    (rest.before (returned b ok h))
  exact (done.before (readyToCall (t:=t) b ok h)).extend (by change b.scalar.cert.cost.fixed+1+(n+3)+6≤_;unfold price;omega)
private theorem done (t : Scratch) :
    Returns p r.policy 2 ⟨q,10,r.form f (r.count f) t⟩ final_ true r.args final_ := by
  have stop := test (r:=r) (t:=t) (Nat.le_refl (r.count f))
  rw [decide_eq_false (Nat.lt_irrefl _)] at stop
  exact ⟨_,(step (b.body.site 10) stop).trans (ret (b.body.site 20)),rfl⟩
theorem scan (ok : r.ready f) (n : Nat) (bound : i+n=r.count f) :
    Returns p r.policy (2+price b*n) ⟨q,10,r.form f i t⟩ m true r.args final_ := by
  induction n generalizing i t with
  | zero=>replace bound : i=r.count f:=bound;subst i;exact done b t
  | succ n ih=>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more b ok (by omega) (ih (by omega))
def build : Adapter.Implementation (spec f) p q where
  cost := ⟨12,price b⟩
  executes r := by
    change Returns p r.policy (12+price b*r.count f) (Machine.frame q r.args) r.mem (decide (r.ready f)) r.args (r.final f)
    by_cases h : r.ready f
    · rw [decide_eq_true h,Windows.final,if_pos h]
      have loop := scan (t:={}) b h (r.count f) (Nat.zero_add _)
      exact (loop.before (Guard.accepted b h)).extend (by omega)
    · rw [decide_eq_false h,Windows.final,if_neg h]
      exact (Guard.refused b h).extend (by omega)
omit b
def read? (f : Format) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec f) p q) := do
  let worker ← Reference.Library.Worker.find? p q 16 (f.scalar? p)
  let b ← body? q (code f worker.name) 13
  return build ⟨worker,b.down⟩
end Numbers.Rows

end ViveProofs.Libraries.Authored
