-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Evaluation

/-! A snapshot is the value of its original expression, produced
    before evaluating the inner subscript and present at every
    visit in that evaluation through the consuming instruction. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core Reference
open Frame.Order.Serial (Entry Visit Stack)

def Earlier (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (e : Surface.Expr) (first dst : Nat) (v : Visit σ) (raw : Reference.Value) :=
  ∃ (old : Visit σ) (key : Nat), old.here p policy oracle worker key ∧ key < first ∧
    Posted p policy oracle worker old v dst raw ∧ Evaluated pool p policy oracle worker e old raw

def Enclosing (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (x : Cells.Query) (l : Cells.Layout) (v : Visit σ) (raw : Reference.Value) :=
  if x.snapshot then Earlier pool p policy oracle worker x.owner l.index.first l.src v raw else Root x p policy oracle worker v raw

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {v : Visit σ} {x : Cells.Query} {m : Mark}

private theorem Plan.supplies (plan : Plan pool p worker.proc expr m) (assoc : Supplies m p worker.proc src first last)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker i) (lo : m.pc < i) (hi : i ≤ last) :
    ∃ raw, liveAt v.slots src = .ok raw ∧ Earlier pool p policy oracle worker expr first src v raw := by
  obtain ⟨old,item,visit,order,got,value⟩ := assoc.previous types saved now lo hi
  exact ⟨item,value,old,m.pc,visit,assoc.earlier,order,plan.interpreted types saved visit got⟩

theorem Earlier.prefix (read : Earlier pool p policy oracle worker expr first dst v raw)
    (saved : Stack p.graph policy oracle root worker ks) :
    ∃ (old : Visit σ) (k : Nat), Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host
      ⟨worker.proc,old.pc,old.slots⟩ ks old.mem old.host ∧ old.here p policy oracle worker k ∧ k < first ∧
      Posted p policy oracle worker old v dst raw ∧ Evaluated pool p policy oracle worker expr old raw := by
  obtain ⟨old,k,now,prior⟩ := read
  exact ⟨old,k,now.active.actual.extend now.active.effects saved.entered,now,prior⟩

theorem Available.during (ok : Available pool p worker.proc x l) (snap : x.snapshot)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker i) (lo : l.index.first ≤ i) (hi : i ≤ l.pc) :
    ∃ raw, liveAt v.slots l.src = .ok raw ∧ Earlier pool p policy oracle worker x.owner l.index.first l.src v raw := by
  simp only [Available,snap,↓reduceIte] at ok
  obtain ⟨m,plan,assoc⟩ := ok
  exact plan.supplies assoc types saved now (Nat.lt_of_lt_of_le assoc.earlier lo) hi

theorem Available.enclosing (ok : Available pool p worker.proc x l)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker l.pc) (item : liveAt v.slots l.src = .ok raw) :
    Enclosing pool p policy oracle worker x l v raw := by
  cases h : x.snapshot <;> simp only [Available,Enclosing,h,Bool.false_eq_true,↓reduceIte] at ok ⊢
  · exact ok.root (now.active.actual.size.symm.trans (types.current saved now.active).width) now item
  · obtain ⟨_,plan,assoc⟩ := ok
    obtain ⟨_,held,seen⟩ := plan.supplies assoc types saved now assoc.held.forward (Nat.le_refl _)
    exact Except.ok.inj (held.symm.trans item) ▸ seen

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
