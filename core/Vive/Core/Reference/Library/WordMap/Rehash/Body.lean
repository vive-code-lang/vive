-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Storage
import Vive.Core.Reference.Library.WordMap.Rehash.Model
import Vive.Core.Reference.Library.WordMap.Home

/-! Layout and live frame of the selected rehash procedure. Its only
    call uses the key’s home calculation, resolved from the graph. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Rehash
open Machine
variable [KeyForm K] {fields : Pair K → List Value} {t u : Table K} {x : Pair K} {k : K}

private def code (call : String) : List Instr :=
  [.step (.scap 5 0) 1 1, .step (.cmp .eq (.reg 2) (.reg 5)) 20 2,
   .step (.sinit 3 (.reg 2)) 3 21,
   .step (.bin .sub 6 (.reg 2) (.lit 1)) 4 4, .step (.set 7 (.lit 0)) 5 5,
   .step (.cmp .lt (.reg 7) (.reg 5)) 6 17,
   .step (.borrowCell 4 0 (.reg 7)) 7 15,
   .step (.scalar 8 (.project 4 ⟨true,[0]⟩)) 22 22,
   .step (.clear 10) 9 9,.step (.call call [] [6,8,10] []) 10 10,.step (.set 9 (.reg 10)) 11 11,
   .step (.smove 0 (.reg 7) 3 (.reg 9)) 15 12,
   .step (.bin .add 11 (.reg 9) (.lit 1)) 13 13,
   .step (.bin .band 9 (.reg 11) (.reg 6)) 14 14,.jump 11,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 16 16,.jump 5,
   .step (.releaseEmpty 0) 18 4,.step (.move 3 0) 19 19,
   .step (.set 1 (.reg 6)) 20 20,.ret true,.ret false,.step (.endLoans [4]) 8 8]

structure Certificate (p : Checked) (q : CheckedProc) (K : Type := UInt64) [KeyForm K] where
  worker : Worker p (Home.Locates K p)
  body : Body q (code worker.name) 9

def certify? [Home.Select K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q K) := do
  let home ← Worker.find? p q 9 (Home.Select.read? (K:=K) p)
  let b ← body? q (code home.name) 9
  return ⟨home,b.down⟩

structure Temp where
  hash : Option Value := none
  pos : Option Value := none
  origin : Option Value := none
  inc : Option Value := none

def slots (fields : Pair K → List Value) (src dst : Table K) (i : Nat) (tmp : Temp) : Slots :=
  #[some (src.backing fields),word (mask src.width),word dst.width.toUInt64,some (dst.backing fields),none,
    word src.width.toUInt64,word (mask dst.width),word i.toUInt64,tmp.hash,tmp.pos,tmp.origin,tmp.inc]

def args (fields : Pair K → List Value) (t : Table K) (n : Nat) := #[some (t.backing fields),word (mask t.width),word n.toUInt64]

theorem test (c : Certificate p q K) (fit : t.width < 2^64) (le : i ≤ t.width) :
    run p policy q m (fuel+1) 5 (slots fields t u i tmp) =
      run p policy q m fuel (if i < t.width then 6 else 17) (slots fields t u i tmp) := by
  let s := slots fields t u i tmp
  have cmp : runOp policy s m (.cmp .lt (.reg 7) (.reg 5)) = .ok ⟨decide (i < t.width),s,m⟩ := by
    rw [←cmp_lt (Nat.lt_of_le_of_lt le fit) fit]; rfl
  simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.body.site 5) cmp

theorem advance (c : Certificate p q K) :
    run p policy q m (fuel+2) 15 (slots fields t u i tmp) = run p policy q m fuel 5 (slots fields t u (i+1) tmp) := by
  let s := slots fields t u i tmp
  let next := slots fields t u (i+1) tmp
  have add : runOp policy s m (.bin .add 7 (.reg 7) (.lit 1)) = .ok ⟨true,next,m⟩ := by
    unfold next slots
    rw [show (i+1).toUInt64 = i.toUInt64+1 by simp]; rfl
  exact (step (c.body.site 15) add).trans (jump (c.body.site 16))

theorem vacant (c : Certificate p q K) (fit : t.width < 2^64) (lt : i < t.width) (hole : t.at? i = none) :
    run p policy q m (fuel+4) 5 (slots fields t u i tmp) = run p policy q m fuel 5 (slots fields t u (i+1) tmp) := by
  let s := slots fields t u i tmp
  have borrow : runOp policy s m (.borrowCell 4 0 (.reg 7)) = .ok ⟨false,s,m⟩ := by
    rw [Backing.borrow (fields := fields) (t := t) rfl rfl (Nat.lt_trans lt fit),hole]
  rw [test c fit (Nat.le_of_lt lt),if_pos lt]
  exact (step (c.body.site 6) borrow).trans (advance c)

def prepare (fields : Pair K → List Value) (t u : Table K) (i : Nat) (k : K) (tmp : Temp) :=
  slots fields t u i {tmp with hash := word (KeyForm.hash k),origin := none}

theorem digest_read (c : Certificate p q K) (fit : t.width < 2^64) (hit : t.at? i = some x) :
    run p policy q m (fuel+5) 5 (slots fields t u i tmp) = run p policy q m fuel 9 (prepare fields t u i x.key tmp) := by
  let s := slots fields t u i tmp
  let loan := s.set! 4 (some (.reference (x.bucket fields)))
  let hash := loan.set! 8 (word (KeyForm.hash x.key))
  let ready := hash.set! 4 none
  have lt := Table.inside hit
  have got : runOp policy s m (.borrowCell 4 0 (.reg 7)) = .ok ⟨true,loan,m⟩ := by
    rw [Backing.borrow (fields := fields) (t := t) rfl rfl (Nat.lt_trans lt fit),hit]
  rw [test c fit (Nat.le_of_lt lt),if_pos lt]
  calc
    _ = run p policy q m (fuel+3) 7 loan := step (c.body.site 6) got
    _ = run p policy q m (fuel+2) 22 hash := step (ok := true) (c.body.site 7) rfl
    _ = run p policy q m (fuel+1) 8 ready := step (ok := true) (c.body.site 22) rfl
    _ = _ := step (ok := true) (c.body.site 8) rfl

end Rehash

end Vive.Core.Reference.Library.WordMap
