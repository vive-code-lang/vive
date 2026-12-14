-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Source

/-! Apply a certified grant at its calling instruction and recover
    its mathematical intervals relative to the caller's parent. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference
variable {k : Kind} {n : Nat} {x : Input} {f : Machine.Frame} {oracle : Provider.Oracle σ}

theorem Selected.invocation {name : String} (w : Selected k n p q)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (x.args k n,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none) :
    Provider.Execution p x.policy oracle f stack x.mem host result mem final ↔
      ∃ reply mid observed, Behavior p w.handler x k n oracle host reply mid observed ∧
        Provider.Continues p x.policy oracle (f.save args [] yes no) stack reply mid observed result mem final :=
  PublicInvocation.invoke (w.correct oracle x host) site prep found ordinary

theorem Request.acceptable {pair : Pair} {r : Request} (inside : pair.separated p) (edges : r.intervals p pair) :
    r.allowed p := by
  simp only [Pair.separated,Window.within,Window.apart,Window.end_] at inside
  cases r <;> simp only [allowed,intervals,Window.end_,UInt64.le_iff_toNat_le] at * <;> try omega
  case window a n =>
    have h : a ≤ p.count := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le p.count a h]
    omega

private theorem Window.eq_ {u v : Window} (start : u.first.toNat = v.first.toNat) (hi : u.end_ = v.end_) : u = v := by
  obtain ⟨i,n⟩ := u
  obtain ⟨j,m⟩ := v
  simp only [Window.end_] at *
  have one : i = j := UInt64.toNat_inj.mp start
  have two : n = m := UInt64.toNat_inj.mp (by omega)
  rw [one,two]

theorem Request.unique {r : Request} {s t : Pair} (l : r.intervals p s) (h : r.intervals p t) : s = t := by
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  cases r <;> simp only [intervals] at l h
  all_goals
    have left : a = c := Window.eq_ (by omega) (by omega)
    have right : b = d := Window.eq_ (by omega) (by omega)
    rw [left,right]

theorem Request.adjacent (p : Window) (cut : UInt64) :
    (Request.ranges 0 cut cut p.count).grant p = (Request.split cut).grant p := by
  simp [Request.grant,Request.allowed,Request.windows]

theorem Request.grant_iff {p : Window} {r : Request} (room : p.room) :
    r.grant p = some pair ↔ pair.separated p ∧ r.intervals p pair := by
  constructor
  · intro h
    unfold grant at h
    split at h <;> try contradiction
    cases h
    exact r.exact room (by assumption)
  · rintro ⟨bounds,exact_⟩
    have valid := Request.acceptable bounds exact_
    simp only [grant,if_pos valid]
    rw [Request.unique (Request.exact room valid).2 exact_]

def Input.bounded (x : Input) (k : Kind) := x.cells.size < UInt64.size ∧ (k.child → x.child.end_ ≤ x.cells.size)

theorem Input.bounds (valid : x.bounded k) : (x.parent k).end_ ≤ x.cells.size ∧ (x.parent k).room := by
  have bounds : (x.parent k).end_ ≤ x.cells.size := by
    unfold parent
    split
    · exact valid.2 (by assumption)
    · simp [Window.end_,UInt64.toNat_ofNat,Nat.mod_eq_of_lt valid.1]
  exact ⟨bounds,Nat.lt_of_le_of_lt bounds valid.1⟩

theorem Input.granted (bounds : x.bounded k) (ok : x.valid k) :
    (x.windows k).separated (x.parent k) ∧ (x.request k).intervals (x.parent k) (x.windows k) ∧
      (x.windows k).left.end_ ≤ x.cells.size ∧ (x.windows k).right.end_ ≤ x.cells.size := by
  obtain ⟨within,room⟩ := Input.bounds bounds
  obtain ⟨fits,exact_⟩ := Request.exact room ok
  exact ⟨fits,exact_,Nat.le_trans fits.1.2 within,Nat.le_trans fits.2.1.2 within⟩

end Vive.Compiler.Correspondence.SlicePair
