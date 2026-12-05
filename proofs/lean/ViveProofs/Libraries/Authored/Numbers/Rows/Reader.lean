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
def price := b.scalar.cert.cost.fixed+11
local notation "m" => r.image f i
local notation "final_" => r.image f (r.count f)
local notation "go" => run p r.policy q
include b
private theorem got (ok : r.ready f) (h : i<r.count f) :
    go m (n+4) 10 (r.form f i t)=go m n 14 (r.got f i t none) := by
  rw [step (b.body.site 10) (test (Nat.le_of_lt h)),decide_eq_true h,if_pos rfl,step (b.body.site 11) select_,if_pos rfl,
    step (b.body.site 12) (source h),if_pos rfl]
  exact step (b.body.site 13) (fetched ok h)
private theorem returned (ok : r.ready f) (h : i<r.count f) :
    go m (n+6) 15 (r.got f i t (r.wrote f i))=go (r.image f (i+1)) n 10 (r.form f (i+1) (r.done f i)) := by
  rw [step (b.body.site 15) received,if_pos rfl,step (b.body.site 16) clear_,if_pos rfl,step (b.body.site 17) (dest h),
    if_pos rfl,step (b.body.site 18) (wrote ok h),if_pos rfl,step (b.body.site 19) bump,if_pos rfl]
  exact jump (b.body.site 20)
omit b in
private theorem resume :
    restoreArgs (moveArgs (r.got f i t none) [11,14]) [11,14] (f.scalar (r.call f i)).out=r.got f i t (r.wrote f i) := by
  simp [restoreArgs,moveArgs,Windows.got,Windows.form,Windows.local_,Array.set!_eq_setIfInBounds,
    Format.scalar,one,Numbers.call,Windows.call,Windows.done,Windows.read,Windows.wrote,Windows.convert,result]
private theorem more (ok : r.ready f) (h : i<r.count f)
    (rest : Returns p r.policy n ⟨q,10,r.form f (i+1) (r.done f i)⟩ (r.image f (i+1)) true r.args final_) :
    Returns p r.policy (n+price b) ⟨q,10,r.form f i t⟩ m true r.args final_ := by
  let req := r.call f i
  have pass : ([11,14].map fun j => (r.got f i t none)[j]!).toArray=(f.scalar req).args := rfl
  have done := b.scalar.call (b.body.site 14) pass (b.scalar.cert.executes req) (Nat.le_refl 2) resume
    (rest.before (returned (t:=t) b ok h))
  exact (done.before (got b ok h)).extend (by change b.scalar.cert.cost.fixed+1+(n+6)+4≤_;unfold price;omega)
private theorem done (t : Scratch) :
    Returns p r.policy 2 ⟨q,10,r.form f (r.count f) t⟩ final_ true r.args final_ := by
  have stop := test (r:=r) (t:=t) (Nat.le_refl (r.count f))
  rw [decide_eq_false (Nat.lt_irrefl _)] at stop
  exact ⟨_,(step (b.body.site 10) stop).trans (ret (b.body.site 21)),rfl⟩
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
  let worker ← Reference.Library.Worker.find? p q 14 (f.scalar? p)
  let b ← body? q (code f worker.name) 14
  return build ⟨worker,b.down⟩
namespace Alias
def code (name : String) : List Instr := [.step (.call name [] [0,1] []) 1 2,.ret true,.ret false]
variable {status : Windows → Bool} {out : Windows → Memory}
def make (w : Reference.Library.Worker p (Adapter.Implementation (model f status out) p))
    (s : Body q (code w.name) 0) : Adapter.Implementation (model f status out) p q where
  cost := ⟨w.cert.cost.fixed+2,w.cert.cost.rate⟩
  executes r := by
    let after := out r
    let ok := status r
    have end_ : Returns p r.policy 1 ⟨q,if ok then 1 else 2,r.args⟩ after ok r.args after := by
      cases ok
      · exact ⟨_,ret (s.site 2),rfl⟩
      · exact ⟨_,ret (s.site 1),rfl⟩
    have pass : ([0,1].map fun i=>r.args[i]!).toArray=(model f status out r).args := rfl
    have restore : restoreArgs (moveArgs r.args [0,1]) [0,1] (model f status out r).out=r.args := rfl
    have call_ := w.call (s.site 0) pass (w.cert.executes r) (Nat.le_refl 2) restore end_
    change Returns _ _ (w.cert.cost.fixed+2+w.cert.cost.rate*r.count f) (Machine.frame q r.args) _ _ _ _
    rw [Machine.frame,entry_vacant_locals s.vacant]
    exact call_.extend (by change w.cert.cost.fixed+w.cert.cost.rate*r.count f+1+1≤_;omega)
def forward? (reader : (p : Checked) → (q : CheckedProc) → Option (Adapter.Implementation (model f status out) p q))
    (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (model f status out) p q) := do
  let worker ← Reference.Library.Worker.find? p q 0 (reader p)
  let b ← body? q (code worker.name) 0
  return make worker b.down
def read? (f : Format) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec f) p q) :=
  forward? (Rows.read? f) p q
end Alias
end Numbers.Rows

end ViveProofs.Libraries.Authored
