-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Aliases
import ViveProofs.Renderer.Motion.Produced

/-! The copy keeps both the original cached value and the amount
    stored in its new visible object. Substitution for a dependency
    is justified by this equality at the label using it. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {w : Worker} {m : Memo} {n : Need} {f : Fragment}

theorem copied (typed : Peeling.Declared w s) (prev : Facts n w.address s)
    (matched : Copied w (.transfer f) n m) (ran : f.exec w.address s = some out) : Stored w.address out.store m := by
  obtain ⟨hit,present⟩ := matched
  unfold copied? at hit
  split at hit <;> try contradiction
  rename_i dst key next eq
  cases Block.transfer.inj eq
  split at hit <;> try contradiction
  rename_i ok
  cases Option.some.inj hit
  obtain ⟨cached,hc,place⟩ := List.mem_map.mp present
  obtain ⟨v,at_,_⟩ := (prev.saved cached hc).value
  change cached.key = key at place
  rw [place] at at_
  obtain ⟨val,ev,got⟩ := assigned_value typed ok.1 ran
  have read := load (ops := .specified) at_
  cases Option.some.inj (read.symm.trans ev)
  simp only [Words.number,intWord_nat] at got
  have same : out.store (w.address key) = s (w.address key) := by
    apply Peeling.preserved _ ran
    simpa [Vive.C.Scalar.Peeling.Stable,Vive.C.Scalar.Peeling.writes,Vive.C.Scalar.Peeling.target] using ok.2
  refine ⟨?_,v,same.trans at_,load got⟩
  change Full w.address out.store [dst]
  simp only [Full,List.mem_singleton,forall_eq]
  exact ⟨v,got⟩

theorem previous (ok : Facts n a s) (found : n.previous key filter = some m) :
    m.expr.eval (get a s) = (Expr.load (.outer key)).eval (get a s) := by
  obtain ⟨_,at_,rhs⟩ := (ok.saved m (List.mem_of_find?_eq_some found)).value
  have hit : (m.key == key && filter m) := by simpa using List.find?_some found
  have eq : m.key = key := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
  rw [←eq]
  exact rhs.trans (load at_).symm

theorem substitute (facts : Facts n a s) (e : Expr) : (n.substitute e).eval (get a s) = e.eval (get a s) := by
  induction e with
  | cast t x ih => rw [Need.substitute,Expr.eval,Expr.eval,ih]
  | wordExtreme greater x y l r => rw [Need.substitute,Expr.eval,Expr.eval,l,r]
  | wordSelect c x y cond ihx ihy => rw [Need.substitute,Expr.eval,Expr.eval,cond,ihx,ihy]
  | binary op x y ihx ihy => rw [Need.substitute,Expr.eval,Expr.eval,ihx,ihy]
  | load obj =>
    cases obj with
    | temp _ => rfl
    | outer key =>
      rw [Need.substitute]
      cases h : n.previous key Memo.direct with
      | none => rfl
      | some memo => exact previous facts h
  | _ => rfl

end ViveProofs.Renderer.Motion
