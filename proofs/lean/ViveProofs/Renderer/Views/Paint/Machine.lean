-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Paint.Bulk
import ViveProofs.Renderer.Views.Paint.Rows
import ViveProofs.Renderer.Views.ScalarTrace

/-! Each lap of the scalar fallback writes the next byte of
    the library fill. Count all intermediate jumps and the
    final test before publishing the common continuation. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Program (Passage)

variable {w : C.Views.Worker} {j : Job} {r : Route} {i : Nat} {s : Slots} {m out : Heap}

private theorem hops (k : Nat) (l : String) :
    ScalarTrace w (path w l k).1 ⟨l,s,m⟩ (.running ⟨(path w l k).2,s,m⟩) := by
  induction k generalizing l with
  | zero => exact .done
  | succ k ih =>
    rw [path]
    split
    · rename_i next hit
      exact (ScalarTrace.one hit rfl rfl).then_ (ih next)
    · exact .done

private theorem visits (h : Captures j w.vars s i) (rows : r.shape j.plan w)
    (space : Room j) (le : n ≤ j.count.toNat) (written : j.prefix m n = some out) :
    ScalarTrace w ((4+(path w r.body w.blocks.length).1)*n)
      ⟨j.plan.fallback,slot s i j.start,m⟩ (.running ⟨j.plan.fallback,slot s i (position j n),out⟩) := by
  induction n generalizing out with
  | zero =>
    cases Option.some.inj written
    simp only [Nat.mul_zero,position,show (0:Nat).toUInt64 = 0 by rfl,UInt64.add_zero]
    exact .done
  | succ n ih =>
    obtain ⟨before,past,write⟩ := Option.bind_eq_some.mp written
    change j.write before (position j n) = some out at write
    have small : n ≤ j.count.toNat := by omega
    have here := space.position small
    have last := space.position (Nat.le_refl _)
    rw [stop_] at last
    have enter : (position j n).toNat < j.stop.toNat := by omega
    have next : position j n + 1 = position j (n+1) := by
      apply UInt64.toNat_inj.mp
      have max := j.stop.toNat_lt
      rw [UInt64.toNat_add,here,space.position le,show (1:UInt64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨test,store,inc,back⟩ := rows
    have a := ScalarTrace.one test rfl (h.test r (m:=before) (position j n))
    rw [if_pos enter] at a
    have b := h.store r (m:=before) enter
    rw [write] at b
    have c := ScalarTrace.one inc rfl (h.increment r (m:=out) (position j n))
    rw [next] at c
    have d := c.then_ (ScalarTrace.one back rfl rfl)
    have lap := ((a.then_ (hops w.blocks.length r.body)).then_ (ScalarTrace.one store rfl b)).then_ d
    have cost (k : Nat) : 1+1+(1+(k+1)) = 4+k := by omega
    rw [cost] at lap
    rw [Nat.mul_succ,Nat.add_comm]
    exact (ih small past).then_ lap

theorem replay (h : Captures j w.vars s i) (rows : r.shape j.plan w) (space : Room j)
    (initial : slot s i j.start = s) (painted : j.memset m = some out) :
    ∃ target, j.finish w s m = some target ∧
      Passage find Packed.portable (j.cost w + 1) (.go w ⟨j.plan.fallback,s,m⟩ ks) (.go w target ks) := by
  have laps := visits h rows space (Nat.le_refl _) painted
  rw [initial,stop_] at laps
  have done := ScalarTrace.one rows.1 rfl (h.test r (m:=out) j.stop)
  rw [if_neg (Nat.lt_irrefl _)] at done
  refine ⟨⟨j.plan.exit,slot s i j.stop,out⟩,?_,?_⟩
  · simp [Job.finish,Job.publish,storeSlot h.index h.live,painted]
  · rw [Job.cost,rows.1,Nat.add_comm]
    exact (laps.then_ done).pass

end ViveProofs.Renderer.Views.Paint
