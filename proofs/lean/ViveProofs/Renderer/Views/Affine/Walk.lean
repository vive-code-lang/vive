-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Control

/-! Under the parsed preheader, the emitted traversal at column i
    agrees with a passage beginning at the residual header for i.
    Reinstating the captured cursor at each lap writes its current
    value, including at the final column count. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine C.Views.Program
open C.Views.Mapping (Timed)
variable {w : Worker} {s base : Slots} {heap : Heap} {find : Resolver} {ks : List Saved} {p : Loop} {i : UInt64}
variable (c : Check find w p) (ok : Active p.toGuard w.vars base n)
variable (keep : Stable p.toGuard w.vars base s) (idx : readWord s c.slot = some i)
include c ok keep idx

private theorem begin_ (lt : i.toNat < n.toNat) :
    Through find w ks p.toGuard base c.slot i c.route.code.last (.go w ⟨p.fallback,s,heap⟩ ks)
      (c.route.begin Packed.portable s heap i) := by
  have left := before (ks:=ks) (heap:=heap) c ok keep idx lt
  have right := traverse (ks:=ks) (heap:=heap) c.route.code c.lap ok lt keep (seed_ok ok keep idx)
  simp only [Route.begin,samePut c.cursor idx]
  exact ⟨left.then_ right.pass,right.fresh⟩

private theorem go (fuel : Nat) (eq : i.toNat + fuel = n.toNat) :
    Passage find Packed.portable (c.route.walk Packed.portable i s heap fuel).steps (.go w ⟨head c.route fuel,s,heap⟩ ks)
      (toFrame w ks (c.route.walk Packed.portable i s heap fuel).result) := by
  induction fuel generalizing s i heap with
  | zero =>
    simp only [Route.walk,samePut c.cursor idx,Option.map_some]
    exact final_ c ok keep idx eq
  | succ k ih =>
    have cur := begin_ (ks:=ks) (heap:=heap) c ok keep idx (by omega)
    have step := cur.pass
    have top : head c.route (k+1) = p.fallback := by simp [head]
    rw [top]
    cases res : (c.route.begin Packed.portable s heap i).result <;> rw [res] at step
    · simp only [Route.walk,Timed.bind,res]; exact step
    · rename_i e
      cases e with
      | exit f => simp only [Route.walk,Timed.bind,res,Timed.charge,Nat.zero_add]; exact step
      | more t m =>
        obtain ⟨stable,seen⟩ := cur.fresh res
        have rem : (i+1).toNat + k = n.toNat := by
          have := n.toNat_lt
          rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
          omega
        have test_ := after (ks:=ks) (heap:=m) c ok stable seen rem
        have rest := ih (heap:=m) stable seen rem
        simp only [Route.walk,Timed.bind,res]
        exact step.then_ (test_.then_ rest)

omit keep idx in
private theorem top_ : head c.route n.toNat = p.fallback := by
  have flow := c.flow
  unfold head
  apply if_pos
  cases e : c.route.pre
  · simp only [Route.shape,e,Bool.false_eq_true,if_false] at flow
    have ne := activeSize ok flow.2.2
    exact .inr (by simpa [←UInt64.toNat_inj] using ne)
  · exact .inl rfl

omit ok keep idx in
private theorem positive (seen : readWord s c.slot = some 0) (nz : c.route.pre ∨ k ≠ 0) :
    0 < (c.route.walk host 0 s heap k).steps := by
  cases k
  · rcases nz with on|no
    · simp [Route.walk,on]
    · contradiction
  · rw [Route.walk]
    apply Nat.lt_of_lt_of_le _ (cost_bind _)
    rw [Route.begin,samePut c.cursor seen]
    have pos := lapCosts (host:=host) (s:=s) (heap:=heap) c.route.code c.lap
    simp only [Timed.charge]
    omega

omit ok keep idx in
theorem passage (ok : Active p.toGuard w.vars f.slots n) (zero : (Key.slot p.cursor).get w.vars f.slots = some 0) :
    0 < (p.run find w Packed.portable f n).steps ∧
    Passage find Packed.portable (p.run find w Packed.portable f n).steps (.go w {f with label := p.fallback} ks)
      (toFrame w ks (p.run find w Packed.portable f n).result) := by
  have start : readWord f.slots c.slot = some 0 := by simpa [Key.get,c.cursor] using zero
  simp only [Loop.run,c.found]
  have flow := c.flow
  apply And.intro
  · apply positive c start
    cases e : c.route.pre
    · simp only [Route.shape,e,Bool.false_eq_true,if_false] at flow
      exact .inr (by simpa [←UInt64.toNat_inj] using activeSize ok flow.2.2)
    · exact .inl rfl
  · have trace := go (heap:=f.heap) (ks:=ks) c ok Stable.refl start n.toNat (by simp)
    rwa [top_ c ok] at trace

omit c keep idx ok in
private theorem rowFirst (path : Sequence find w l xs) (valid : path.check g idx' (seed w.vars g idx')) :
    advance find w ⟨l,s,heap⟩ ks = Program.ordinary find w ⟨l,s,heap⟩ ks := by
  cases path with
  | stop _ => simp [Sequence.check,seed,col,advanced] at valid
  | jump hit _ | invoke _ _ hit _ _ _ => simp only [advance,hit]
  | row cold _ _ _ hit dest _ _ =>
    cases cold <;> first | contradiction | simp only [advance,hit]

omit keep idx ok in
theorem first : advance find w ⟨p.fallback,s,heap⟩ ks = Program.ordinary find w ⟨p.fallback,s,heap⟩ ks := by
  have flow := c.flow
  cases e : c.route.pre <;> simp [Route.shape,e] at flow
  · rw [←flow.1]; exact rowFirst c.route.code c.lap
  · have h := flow.1
    unfold picks at h
    cases eq : w.fetch p.fallback <;> simp [eq] at h
    rcases h with rfl|rfl <;> simp only [advance,eq]

end ViveProofs.Renderer.Views.Affine
