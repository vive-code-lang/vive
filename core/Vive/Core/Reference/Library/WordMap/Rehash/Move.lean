-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Rehash.Body

/-! Transferring a resident follows its new probe path. Occupied targets
    leave both backings unchanged. The first vacancy accepts the full
    bucket and the source scan advances past the vacated origin. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Rehash
open Machine
variable [KeyForm K] {fields : Pair K → List Value} {t u : Table K} {x : Pair K} {k : K}

private def temp (width : Nat) (k : K) (j : Nat) (inc : Option Value) : Temp :=
  ⟨word (KeyForm.hash k),word j.toUInt64,word (KeyForm.home width k).toUInt64,inc⟩
private def seek (fields : Pair K → List Value) (t u : Table K) (i : Nat) (k : K) (j : Nat) (inc : Option Value) :=
  slots fields t u i (temp u.width k j inc)

private theorem skip (c : Certificate p q K) (layout : Layout u.width) (hit : u.at? j = some y) :
    ∃ tmp, run p policy q m (fuel+4) 11 (seek fields t u i k j inc) =
      run p policy q m fuel 11 (seek fields t u i k (next u.width j) tmp) := by
  let plus := word (j.toUInt64+1)
  let s := seek fields t u i k j inc
  let added := seek fields t u i k j plus
  let advanced := seek fields t u i k (next u.width j) plus
  have lt := Table.inside hit
  have blocked : runOp policy s m (.smove 0 (.reg 7) 3 (.reg 9)) = .ok ⟨false,s,m⟩ :=
    Backing.blocked (fields := fields) (t := t) (value := i.toUInt64) rfl rfl rfl rfl (Nat.lt_trans lt layout.fits) hit
  have band : runOp policy added m (.bin .band 9 (.reg 11) (.reg 6)) = .ok ⟨true,advanced,m⟩ := by
    unfold advanced seek temp
    rw [←next_op layout lt]; rfl
  refine ⟨plus,?_⟩
  calc
    _ = run p policy q m (fuel+3) 12 s := step (c.body.site 11) blocked
    _ = run p policy q m (fuel+2) 13 added := step (ok := true) (c.body.site 12) rfl
    _ = run p policy q m (fuel+1) 14 advanced := step (c.body.site 13) band
    _ = _ := jump (c.body.site 14)

private theorem place [DecidableEq K] (c : Certificate p q K) (fit : t.width < 2^64) (v : t.Moving u) (hit : t.at? i = some x) :
    ∃ tmp, run p policy q m (fuel+3+4*u.depth x.key) 11 (seek fields t u i x.key (KeyForm.home u.width x.key) inc) =
      run p policy q m fuel 5 (slots fields (t.put i none) (u.add x) (i+1) tmp) := by
  let j := u.cursor x.key
  let dst := u.add x
  let src := t.put i none
  obtain ⟨a,path⟩ := v.valid.approach (fuel := fuel+3) (site := 11) (tmp := inc) (k := x.key) (policy := policy)
    (m := m) 4 (seek fields t u i x.key) (fun _ _ _ _ atSlot _ => skip c v.valid.layout atSlot)
  let tmp := temp u.width x.key j a
  let s := seek fields t u i x.key j a
  let out := slots fields src dst i tmp
  have ok := v.valid.cursor_lt (v.space hit).nz x.key
  have free : u.at? j = none := by rw [v.valid.terminal,v.missing hit]; rfl
  have mov : runOp policy s m (.smove 0 (.reg 7) 3 (.reg 9)) = .ok ⟨true,out,m⟩ := by
    rw [Backing.smove (fields := fields) (t := t) (u := u) rfl rfl (by decide) rfl rfl (Nat.lt_trans (Table.inside hit) fit)
      (Nat.lt_trans ok v.valid.layout.fits) hit ok free]
    unfold out slots src dst
    simp only [Table.put_width,Table.add_width]; rfl
  exact ⟨tmp,path.trans ((step (c.body.site 11) mov).trans (advance c))⟩

private theorem received (t u : Table K) (i : Nat) (k : K) (tmp : Temp) :
    restoreArgs (prepare fields t u i k tmp) [6,8,10] (Home.output u.width k) =
      (prepare fields t u i k tmp).set! 10 (word (KeyForm.home u.width k).toUInt64) := rfl

theorem resident [DecidableEq K] (c : Certificate p q K) (fit : t.width < 2^64) (v : t.Moving u) (hit : t.at? i = some x)
    (rest : ∀ tmp, Returns p policy fuel ⟨q,5,slots fields (t.put i none) (u.add x) (i+1) tmp⟩ m true out final) :
    Returns p policy (fuel+14+4*u.depth x.key) ⟨q,5,slots fields t u i tmp⟩ m true out final := by
  let ready := prepare fields t u i x.key tmp
  let returned := ready.set! 10 (word (KeyForm.home u.width x.key).toUInt64)
  let n := fuel+3+4*u.depth x.key
  obtain ⟨after_,walk⟩ := place (fields := fields) (fuel := fuel) (inc := tmp.inc) (policy := policy) (m := m) c fit v hit
  have loc := c.worker.cert.runs (policy:=policy) (m:=m) v.valid.layout.fits x.key
  have continued := (rest after_).before walk
  have copy : Returns p policy (n+1) ⟨q,10,returned⟩ m true out final :=
    continued.before (step (ok := true) (c.body.site 10) rfl)
  have call : Returns p policy (3+1+(n+1)) ⟨q,9,ready⟩ m true out final :=
    c.worker.call (c.body.site 9) rfl loc (Nat.le_refl 3) (received ..) copy
  exact (call.before (digest_read c fit hit)).extend (by unfold n; omega)

end Rehash

end Vive.Core.Reference.Library.WordMap
