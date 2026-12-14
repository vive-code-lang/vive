-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Rehash.Loop
import Vive.Core.Reference.Library.WordMap.Rehash.Outcome

/-! The selected rehash procedure implements staged replacement. The
    old backing survives denial and same-width requests. A successful
    transfer returns every old pair and releases the old storage. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Rehash
open Machine
variable [KeyForm K] {fields : Pair K → List Value} {t u : Table K} {x : Pair K} {k : K}

variable {n : Nat} {policy : RunPolicy} {m : Memory}

private def tested (fields : Pair K → List Value) (t : Table K) (n : Nat) : Slots :=
  #[some (t.backing fields),word (mask t.width),word n.toUInt64,none,none,word t.width.toUInt64,none,none,none,none,none,none]

private theorem prelude (c : Certificate p q K) (fit : t.width < 2^64) (width : n < 2^64) :
    exec p policy (fuel+2) (frame q (args fields t n)) [] m =
      run p policy q m fuel (if n = t.width then 20 else 2) (tested fields t n) := by
  let start := (args fields t n) ++ Array.replicate 9 none
  let b := tested fields t n
  have store : readIndexed start 0 = .ok (t.len,t.records fields) := rfl
  have getCap : runOp policy start m (.scap 5 0) = .ok ⟨true,b,m⟩ := by
    simp only [runOp,store,Table.records_size,bind,Except.bind,pure,Except.pure]; rfl
  have eq : IR.Cmp.eq.eval n.toUInt64 t.width.toUInt64 = decide (n = t.width) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' width]
  have cmp : runOp policy b m (.cmp .eq (.reg 2) (.reg 5)) = .ok ⟨decide (n = t.width),b,m⟩ := by rw [←eq]; rfl
  rw [frame,entry_vacant_locals c.body.vacant]
  calc
    _ = run p policy q m (fuel+1) 1 b := step (c.body.site 0) getCap
    _ = _ := by simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.body.site 1) cmp

private theorem start (c : Certificate p q K) (fit : t.width < 2^64) (width : n < 2^64)
    (diff : n ≠ t.width) (res : Reference.request policy m n = (true,m')) :
    exec p policy (fuel+5) (frame q (args fields t n)) [] m =
      run p policy q m' fuel 5 (slots fields t (Table.blank n K) 0 {}) := by
  let b := tested fields t n
  let v := b.set! 3 (some ((Table.blank n K).backing fields))
  let mask_ := v.set! 6 (word (mask n))
  have init : runOp policy b m (.sinit 3 (.reg 2)) = .ok ⟨true,v,m'⟩ := Backing.sinit (fields := fields) rfl width res
  have move : runOp policy mask_ m' (.set 7 (.lit 0)) = .ok ⟨true,slots fields t (Table.blank n K) 0 {},m'⟩ := by
    unfold slots; rw [Table.blank_width]; rfl
  rw [prelude c fit width,if_neg diff]
  calc
    _ = run p policy q m' (fuel+2) 3 v := step (c.body.site 2) init
    _ = run p policy q m' (fuel+1) 4 mask_ := step (ok := true) (c.body.site 3) rfl
    _ = _ := step (c.body.site 4) move

private theorem refusal_ (c : Certificate p q K) (fit : t.width < 2^64) (width : n < 2^64)
    (diff : n ≠ t.width) (res : Reference.request policy m n = (false,m')) :
    Returns p policy 4 (frame q (args fields t n)) m false (args fields t n) m' := by
  have denied : runOp policy (tested fields t n) m (.sinit 3 (.reg 2)) = .ok ⟨false,tested fields t n,m'⟩ :=
    Backing.sinit (fields := fields) rfl width res
  refine ⟨tested fields t n,?_,rfl⟩
  rw [prelude c fit width,if_neg diff]
  exact (step (c.body.site 2) denied).trans (ret (c.body.site 21))

private theorem noop (c : Certificate p q K) (fit : t.width < 2^64) :
    Returns p policy 3 (frame q (args fields t t.width)) m true (args fields t t.width) m := by
  refine ⟨tested fields t t.width,?_,rfl⟩
  rw [prelude c fit fit,if_pos rfl]
  exact ret (c.body.site 20)

def cost (t : Table K) (n : Nat) := work t.width t.len n + 10

theorem Certificate.rehashes [DecidableEq K] (c : Certificate p q K) (v : t.Valid) (layout : Layout n) (enough : t.len ≤ room n) :
    let result := resize t n policy m
    Returns p policy (cost t n) (frame q (args fields t n)) m result.ok (args fields result.table n) result.mem := by
  dsimp only
  by_cases diff : n = t.width
  · subst n
    rw [kept]
    exact (noop c v.layout.fits).extend (by unfold cost; omega)
  cases res : Reference.request policy m n with
  | mk ok m' =>
    cases ok
    · rw [denied diff res]
      exact (refusal_ c v.layout.fits layout.fits diff res).extend (by unfold cost; omega)
    rw [resized diff res]
    have rest := scan (fields := fields) (policy := policy) (m := m') (tmp := {}) c v.layout.fits
      (Table.prepare v.unique layout enough) (Nat.zero_add t.width) (by simp [Table.EmptyBefore])
    rw [Table.blank_width] at rest
    exact rest.before (start c v.layout.fits layout.fits diff res)

end Rehash

end Vive.Core.Reference.Library.WordMap
