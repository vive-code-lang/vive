-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Repair
import Vive.Core.Reference.Library.WordMap.Home

/-! The selected close loop advances once per bucket, checking the
    next resident and taking its cached hash before moving any slot. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

namespace Close
open Machine
variable {t : Table} {x : Pair}

private def code (callee : String) : List Instr :=
  [.step (.set 5 (.reg 2)) 1 1,
   .step (.bin .add 6 (.reg 5) (.lit 1)) 2 2,
   .step (.bin .band 5 (.reg 6) (.reg 1)) 3 3,
   .step (.borrowCell 4 0 (.reg 5)) 4 16,
   .step (.scalar 3 (.project 4 ⟨true,[0]⟩)) 5 5,.jump 17,
   .step (.set 7 (.reg 3)) 7 7,.step (.call callee [] [1,7] []) 8 8,
   .step (.bin .sub 8 (.reg 2) (.reg 7)) 9 9,
   .step (.bin .band 9 (.reg 8) (.reg 1)) 10 10,
   .step (.bin .sub 10 (.reg 5) (.reg 7)) 11 11,
   .step (.bin .band 11 (.reg 10) (.reg 1)) 12 12,
   .step (.cmp .lt (.reg 9) (.reg 11)) 13 1,
   .step (.smove 0 (.reg 5) 0 (.reg 2)) 14 1,
   .step (.set 2 (.reg 5)) 15 15,.jump 1,.ret true,.step (.endLoans [4]) 18 18,.jump 6]

structure Certificate (p : Checked) (q : CheckedProc) where
  worker : Worker p Home.Certificate
  body : Body q (code worker.name) 9

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let w ← Worker.find? p q 7 Home.certify?
  let b ← body? q (code w.name) 9
  return ⟨w,b.down⟩

structure Temp where
  hash : Option Value := none
  inc : Option Value := none
  home : Option Value := none
  left : Option Value := none
  lh : Option Value := none
  right : Option Value := none
  rh : Option Value := none

def args (t : Table) (hole : Nat) := #[some t.storage,word (mask t.width),word hole.toUInt64]
def slots (t : Table) (hole pos : Nat) (tmp : Temp) :=
  #[some t.storage,word (mask t.width),word hole.toUInt64,tmp.hash,none,word pos.toUInt64,tmp.inc,tmp.home,
    tmp.left,tmp.lh,tmp.right,tmp.rh]

private def plus (tmp : Temp) (pos : Nat) := {tmp with inc := word (pos.toUInt64+1)}

private theorem go (c : Certificate p q) (v : Chain t b hole pos) :
    run p policy q m (fuel+2) 1 (slots t hole pos tmp) =
      run p policy q m fuel 3 (slots t hole (following t pos) (plus tmp pos)) := by
  let mid := slots t hole pos (plus tmp pos)
  let dest := slots t hole (following t pos) (plus tmp pos)
  have band : runOp policy mid m (.bin .band 5 (.reg 6) (.reg 1)) = .ok ⟨true,dest,m⟩ := by
    unfold dest following slots
    rw [←next_op v.layout v.cursor]; rfl
  calc
    _ = run p policy q m (fuel+1) 2 mid := step (ok := true) (c.body.site 1) rfl
    _ = _ := step (c.body.site 2) band

theorem vacant (c : Certificate p q) (v : Chain t b hole pos) (stop : t.at? (following t pos) = none) :
    Returns p policy 4 ⟨q,1,slots t hole pos tmp⟩ m true (args t hole) m := by
  let i := following t pos
  have fit : i < 2^64 := Nat.lt_trans (next_lt v.cursor) v.layout.fits
  let s := slots t hole i (plus tmp pos)
  have test : runOp policy s m (.borrowCell 4 0 (.reg 5)) = .ok ⟨false,s,m⟩ := by
    rw [Table.borrow (t := t) rfl rfl fit,stop]
  refine ⟨s,?_,rfl⟩
  exact (go c v).trans ((step (c.body.site 3) test).trans (ret (c.body.site 16)))

def loaded (tmp : Temp) (pos : Nat) (k : UInt64) :=
  {plus tmp pos with hash := word (digest k), home := word (digest k)}

theorem fetch (c : Certificate p q) (v : Chain t b hole pos) (hit : t.at? (following t pos) = some x) :
    run p policy q m (fuel+8) 1 (slots t hole pos tmp) =
      run p policy q m fuel 7 (slots t hole (following t pos) (loaded tmp pos x.key)) := by
  let i := following t pos
  let s := slots t hole i (plus tmp pos)
  let borrowed := s.set! 4 (some (.reference x.record))
  let hashed := borrowed.set! 3 (word (digest x.key))
  let done := hashed.set! 4 none
  have test : runOp policy s m (.borrowCell 4 0 (.reg 5)) = .ok ⟨true,borrowed,m⟩ := by
    rw [Table.borrow (t := t) rfl rfl (Nat.lt_trans (Table.inside hit) v.layout.fits),hit]
  calc
    _ = run p policy q m (fuel+6) 3 s := go c v
    _ = run p policy q m (fuel+5) 4 borrowed := step (c.body.site 3) test
    _ = run p policy q m (fuel+4) 5 hashed := step (ok := true) (c.body.site 4) rfl
    _ = run p policy q m (fuel+3) 17 hashed := jump (c.body.site 5)
    _ = run p policy q m (fuel+2) 18 done := step (ok := true) (c.body.site 17) rfl
    _ = run p policy q m (fuel+1) 6 done := jump (c.body.site 18)
    _ = _ := step (ok := true) (c.body.site 6) rfl

end Close

end Remove

end Vive.Core.Reference.Library.WordMap
