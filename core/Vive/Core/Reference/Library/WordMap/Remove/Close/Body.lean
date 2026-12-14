-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Repair
import Vive.Core.Reference.Library.WordMap.Home

/-! The selected close loop advances once per bucket, checking the
    next resident and taking its cached hash before moving any slot. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

namespace Close
open Machine
variable {K : Type} [KeyForm K] {k : K} {t : Table K} {x : Pair K} {read : Pair K → Value}

private def code (callee : String) : List Instr :=
  [.step (.set 4 (.reg 2)) 1 1,
   .step (.bin .add 5 (.reg 4) (.lit 1)) 2 2,
   .step (.bin .band 4 (.reg 5) (.reg 1)) 3 3,
   .step (.borrowCell 3 0 (.reg 4)) 4 16,
   .step (.scalar 6 (.project 3 ⟨true,[0]⟩)) 17 17,
   .step (.clear 8) 6 6,.step (.call callee [] [1,6,8] []) 7 7,.step (.set 7 (.reg 8)) 8 8,
   .step (.bin .sub 9 (.reg 2) (.reg 8)) 9 9,
   .step (.bin .band 10 (.reg 9) (.reg 1)) 10 10,
   .step (.bin .sub 11 (.reg 4) (.reg 8)) 11 11,
   .step (.bin .band 12 (.reg 11) (.reg 1)) 12 12,
   .step (.cmp .lt (.reg 10) (.reg 12)) 13 1,
   .step (.smove 0 (.reg 4) 0 (.reg 2)) 14 1,
   .step (.set 2 (.reg 4)) 15 15,.jump 1,.ret true,.step (.endLoans [3]) 5 5]

structure Certificate (p : Checked) (q : CheckedProc) (K : Type := UInt64) [KeyForm K] where
  worker : Worker p (Home.Locates K p)
  body : Body q (code worker.name) 10

def certify? [Home.Select K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q K) := do
  let w ← Worker.find? p q 6 (Home.Select.read? (K:=K) p)
  let b ← body? q (code w.name) 10
  return ⟨w,b.down⟩

structure Temp where
  hash : Option Value := none
  inc : Option Value := none
  home : Option Value := none
  origin : Option Value := none
  left : Option Value := none
  lh : Option Value := none
  right : Option Value := none
  rh : Option Value := none

def args (read : Pair K → Value) (t : Table K) (hole : Nat) := #[some (t.storage read),word (mask t.width),word hole.toUInt64]
def slots (read : Pair K → Value) (t : Table K) (hole pos : Nat) (tmp : Temp) :=
  #[some (t.storage read),word (mask t.width),word hole.toUInt64,none,word pos.toUInt64,tmp.inc,tmp.hash,tmp.home,tmp.origin,
    tmp.left,tmp.lh,tmp.right,tmp.rh]

private def plus (tmp : Temp) (pos : Nat) := {tmp with inc := word (pos.toUInt64+1)}

private theorem go (c : Certificate p q K) (v : Chain t b hole pos) :
    run p policy q m (fuel+2) 1 (slots read t hole pos tmp) =
      run p policy q m fuel 3 (slots read t hole (following t pos) (plus tmp pos)) := by
  let mid := slots read t hole pos (plus tmp pos)
  let dest := slots read t hole (following t pos) (plus tmp pos)
  have band : runOp policy mid m (.bin .band 4 (.reg 5) (.reg 1)) = .ok ⟨true,dest,m⟩ := by
    unfold dest following slots
    rw [←next_op v.layout v.cursor]; rfl
  calc
    _ = run p policy q m (fuel+1) 2 mid := step (ok := true) (c.body.site 1) rfl
    _ = _ := step (c.body.site 2) band

theorem vacant (c : Certificate p q K) (v : Chain t b hole pos) (stop : t.at? (following t pos) = none) :
    Returns p policy 4 ⟨q,1,slots read t hole pos tmp⟩ m true (args read t hole) m := by
  let i := following t pos
  have fit : i < 2^64 := Nat.lt_trans (next_lt v.cursor) v.layout.fits
  let s := slots read t hole i (plus tmp pos)
  have test : runOp policy s m (.borrowCell 3 0 (.reg 4)) = .ok ⟨false,s,m⟩ := by
    rw [Table.borrow (read := read) (t := t) rfl rfl fit,stop]
  refine ⟨s,?_,rfl⟩
  exact (go c v).trans ((step (c.body.site 3) test).trans (ret (c.body.site 16)))

def loaded (tmp : Temp) (pos : Nat) (k : K) :=
  {plus tmp pos with hash := word (KeyForm.hash k), origin := none}

theorem fetch (c : Certificate p q K) (v : Chain t b hole pos) (hit : t.at? (following t pos) = some x) :
    run p policy q m (fuel+6) 1 (slots read t hole pos tmp) =
      run p policy q m fuel 6 (slots read t hole (following t pos) (loaded tmp pos x.key)) := by
  let i := following t pos
  let s := slots read t hole i (plus tmp pos)
  let borrowed := s.set! 3 (some (.reference (x.record read)))
  let hashed := borrowed.set! 6 (word (KeyForm.hash x.key))
  let done := hashed.set! 3 none
  have test : runOp policy s m (.borrowCell 3 0 (.reg 4)) = .ok ⟨true,borrowed,m⟩ := by
    rw [Table.borrow (read := read) (t := t) rfl rfl (Nat.lt_trans (Table.inside hit) v.layout.fits),hit]
  calc
    _ = run p policy q m (fuel+4) 3 s := go c v
    _ = run p policy q m (fuel+3) 4 borrowed := step (c.body.site 3) test
    _ = run p policy q m (fuel+2) 17 hashed := step (ok := true) (c.body.site 4) rfl
    _ = run p policy q m (fuel+1) 5 done := step (ok := true) (c.body.site 17) rfl
    _ = _ := step (ok := true) (c.body.site 5) rfl

end Close

end Remove

end Vive.Core.Reference.Library.WordMap
