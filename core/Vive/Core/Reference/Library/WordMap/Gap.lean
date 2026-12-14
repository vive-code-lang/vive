-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Home
import Vive.Core.Reference.Library.WordMap.Storage

/-! After rehashing, the selected gap finder recomputes the home slot
    and locates the first vacancy in the new backing. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Gap
open Machine
variable [KeyForm K] {fields : Pair K → List Value} {t : Table K} {k : K}

private def code (name : String) : List Instr :=
  [.step (.call name [] [1,2,3] []) 1 6,
   .step (.shas 0 (.reg 3)) 2 5,.step (.bin .add 4 (.reg 3) (.lit 1)) 3 3,
   .step (.bin .band 3 (.reg 4) (.reg 1)) 4 4,.jump 1,.ret true,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) (K : Type := UInt64) [KeyForm K] where
  home : Worker p (Home.Locates K p)
  body : Body q (code home.name) 1

def certify? [Home.Select K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q K) := do
  let w ← Worker.find? p q 0 (Home.Select.read? (K:=K) p)
  let b ← body? q (code w.name) 1
  return ⟨w,b.down⟩

def args (fields : Pair K → List Value) (t : Table K) (k : K) := #[some (t.backing fields),word (mask t.width),word (KeyForm.hash k),none]
def output [DecidableEq K] (fields : Pair K → List Value) (t : Table K) (k : K) := (args fields t k).set! 3 (word (t.cursor k).toUInt64)
private def slots (fields : Pair K → List Value) (t : Table K) (k : K) (i : Nat) (tmp : Option Value) :=
  #[some (t.backing fields),word (mask t.width),word (KeyForm.hash k),word i.toUInt64,tmp]

private theorem test (fit : i < 2^64) : runOp policy (slots fields t k i tmp) m (.shas 0 (.reg 3)) =
    .ok ⟨(t.at? i).isSome,slots fields t k i tmp,m⟩ := by
  let s := slots fields t k i tmp
  have table : readIndexed s 0 = .ok (t.len,t.records fields) := rfl
  have pos : readArg s (.reg 3) = .ok i.toUInt64 := rfl
  change runOp _ s _ _ = _
  simp only [runOp,table,pos,UInt64.toNat_ofNat_of_lt' fit,Table.records_at,Option.isSome_map',
    bind,Except.bind,pure,Except.pure]; rfl

private theorem skip (c : Certificate p q K) (v : Layout t.width) (hit : t.at? i = some x) :
    ∃ tmp', run p policy q m (fuel+4) 1 (slots fields t k i tmp) = run p policy q m fuel 1 (slots fields t k (next t.width i) tmp') := by
  let s := slots fields t k i tmp
  let inc := word (i.toUInt64+1)
  let added := slots fields t k i inc
  let next_ := slots fields t k (next t.width i) inc
  have inside := Table.inside hit
  have yes : runOp policy s m (.shas 0 (.reg 3)) = .ok ⟨true,s,m⟩ := by
    rw [test (Nat.lt_trans inside v.fits),hit]; rfl
  have go : runOp policy added m (.bin .band 3 (.reg 4) (.reg 1)) = .ok ⟨true,next_,m⟩ := by
    unfold next_ slots; rw [←next_op v inside]; rfl
  refine ⟨inc,?_⟩
  calc
    _ = run p policy q m (fuel+3) 2 s := step (c.body.site 1) yes
    _ = run p policy q m (fuel+2) 3 added := step (ok := true) (c.body.site 2) rfl
    _ = run p policy q m (fuel+1) 4 next_ := step (c.body.site 3) go
    _ = _ := jump (c.body.site 4)

private theorem find [DecidableEq K] (c : Certificate p q K) (v : t.Valid) (miss : t.get k = none) :
    Returns p policy (2+4*t.depth k) ⟨q,1,slots fields t k (KeyForm.home t.width k) none⟩ m true (output fields t k) m := by
  obtain ⟨tmp,walk⟩ := v.approach (m := m) (policy := policy) (k := k) (tmp := none) (fuel := 2)
    4 (slots fields t k) (fun _ _ _ _ hit _ => skip c v.layout hit)
  let s := slots fields t k (t.cursor k) tmp
  have no : runOp policy s m (.shas 0 (.reg 3)) = .ok ⟨false,s,m⟩ := by
    rw [test (v.cursor_fit k),v.terminal,miss]; rfl
  exact ⟨s,walk.trans ((step (c.body.site 1) no).trans (ret (c.body.site 5))),rfl⟩

private theorem resume (a b c d : Option Value) :
    restoreArgs #[a,b,c,none,none] [1,2,3] #[b,c,d] = #[a,b,c,d,none] := rfl

theorem Certificate.locates [DecidableEq K] (c : Certificate p q K) (v : t.Valid) (miss : t.get k = none) :
    Returns p policy (6+4*t.depth k) (frame q (args fields t k)) m true (output fields t k) m := by
  let s := #[some (t.backing fields),word (mask t.width),word (KeyForm.hash k),none,none]
  have loc := c.home.cert.runs (policy:=policy) (m:=m) v.layout.fits k
  have call : Returns p policy (3+1+(2+4*t.depth k)) ⟨q,0,s⟩ m true (output fields t k) m :=
    c.home.call (c.body.site 0) rfl loc (Nat.le_refl 3) (resume _ _ _ _) (find c v miss)
  rw [frame,entry_vacant_locals c.body.vacant,show 6+4*t.depth k = 3+1+(2+4*t.depth k) by omega]
  exact call

end Gap

end Vive.Core.Reference.Library.WordMap
