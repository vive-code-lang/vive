-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Close.Body

/-! Masked subtraction compares distances on the circle. The move
    relocates the entire pair only if its probe chain crosses the hole. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

namespace Close
open Machine
variable {K : Type} [KeyForm K] {k : K} {t : Table K} {x : Pair K} {read : Pair K → Value}

def located (tmp : Temp) (t : Table K) (k : K) :=
  let pos := word (KeyForm.home t.width k).toUInt64
  {tmp with home := pos,origin := pos}

theorem test (c : Certificate p q K) (layout : Layout t.width) (gap : hole < t.width) (idx : i < t.width) :
    ∃ last, run p policy q m (fuel+5) 8 (slots read t hole i (located tmp t k)) =
      run p policy q m fuel (if crosses t k hole i then 13 else 1) (slots read t hole i last) := by
  let root := KeyForm.home t.width k
  let start := located tmp t k
  let s := slots read t hole i
  let u := t.dist k hole
  let v := t.dist k i
  let a := {start with left := word (hole.toUInt64-root.toUInt64)}
  let b := {a with lh := word u.toUInt64}
  let d := {b with right := word (i.toUInt64-root.toUInt64)}
  let e := {d with rh := word v.toUInt64}
  have lt := KeyForm.inside k (show 0 < t.width by omega)
  have bandA : runOp policy (s a) m (.bin .band 10 (.reg 9) (.reg 1)) = .ok ⟨true,s b,m⟩ := by
    unfold b u Table.dist
    rw [←distance_op layout lt gap]; rfl
  have bandB : runOp policy (s d) m (.bin .band 12 (.reg 11) (.reg 1)) = .ok ⟨true,s e,m⟩ := by
    unfold e v Table.dist
    rw [←distance_op layout lt idx]; rfl
  have cmp : runOp policy (s e) m (.cmp .lt (.reg 10) (.reg 12)) = .ok ⟨decide (crosses t k hole i),s e,m⟩ := by
    have le : u < 2^64 := Nat.lt_trans (distance_lt lt gap) layout.fits
    have hi : v < 2^64 := Nat.lt_trans (distance_lt lt idx) layout.fits
    have branch : decide (crosses t k hole i) = IR.Cmp.lt.eval u.toUInt64 v.toUInt64 := (cmp_lt le hi).symm
    rw [branch]; rfl
  refine ⟨e,?_⟩
  calc
    _ = run p policy q m (fuel+4) 9 (s a) := step (ok := true) (c.body.site 8) rfl
    _ = run p policy q m (fuel+3) 10 (s b) := step (c.body.site 9) bandA
    _ = run p policy q m (fuel+2) 11 (s d) := step (ok := true) (c.body.site 10) rfl
    _ = run p policy q m (fuel+1) 12 (s e) := step (c.body.site 11) bandB
    _ = _ := by simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.body.site 12) cmp

theorem move (c : Certificate p q K) (v : Chain t b hole pos) (hit : t.at? i = some x) :
    run p policy q m (fuel+3) 13 (slots read t hole i tmp) = run p policy q m fuel 1 (slots read (t.move i hole x) i i tmp) := by
  let dst := t.move i hole x
  let s := slots read t hole i tmp
  let mid := slots read dst hole i tmp
  let last := slots read dst i i tmp
  have op : runOp policy s m (.smove 0 (.reg 4) 0 (.reg 2)) = .ok ⟨true,mid,m⟩ := by
    rw [Table.smove_self (read := read) (t := t) rfl rfl rfl v.layout.fits hit v.gap v.empty]
    unfold mid slots dst
    rw [Table.move_width]; rfl
  calc
    _ = run p policy q m (fuel+2) 14 mid := step (c.body.site 13) op
    _ = run p policy q m (fuel+1) 15 last := step (ok := true) (c.body.site 14) rfl
    _ = _ := jump (c.body.site 15)

private theorem received (t : Table K) (pos hole i : Nat) (k : K) (tmp : Temp) :
    let s := slots read t hole i (loaded tmp pos k)
    restoreArgs s [1,6,8] (Home.output t.width k) =
      s.set! 8 (word (KeyForm.home t.width k).toUInt64) := rfl

theorem resident (c : Certificate p q K) (v : Chain t b hole pos) (hit : t.at? (following t pos) = some x)
    (placed : crosses t x.key hole (following t pos) → ∀ e, Returns p policy fuel
      ⟨q,1,slots read (t.move (following t pos) hole x) (following t pos) (following t pos) e⟩ m true out m)
    (kept : ¬crosses t x.key hole (following t pos) → ∀ e, Returns p policy fuel
      ⟨q,1,slots read t hole (following t pos) e⟩ m true out m) :
    Returns p policy (fuel+20) ⟨q,1,slots read t hole pos tmp⟩ m true out m := by
  let i := following t pos
  let pending := loaded tmp pos x.key
  let s := slots read t hole i pending
  let received_ := s.set! 8 (word (KeyForm.home t.width x.key).toUInt64)
  let active := slots read t hole i (located pending t x.key)
  have loc := c.worker.cert.runs (policy:=policy) (m:=m) v.layout.fits x.key
  obtain ⟨data,path_⟩ := test (policy := policy) (m := m) (fuel := fuel+3) (tmp := pending) (k := x.key)
    c v.layout v.gap (Table.inside hit)
  have cont : Returns p policy (fuel+8) ⟨q,8,active⟩ m true out m := by
    by_cases h : crosses t x.key hole (following t pos)
    · rw [if_pos h] at path_
      exact (placed h data).before (path_.trans (move c v hit))
    · rw [if_neg h] at path_
      exact ((kept h data).extend (fuel := fuel+3) (by omega)).before path_
  have copy : Returns p policy (fuel+9) ⟨q,7,received_⟩ m true out m :=
    cont.before (step (ok := true) (c.body.site 7) rfl)
  have call : Returns p policy (3+1+(fuel+9)) ⟨q,6,s⟩ m true out m :=
    c.worker.call (c.body.site 6) rfl loc (Nat.le_refl 3) (received ..) copy
  exact (call.before (fetch c v hit)).extend (by omega)

end Close

end Remove

end Vive.Core.Reference.Library.WordMap
