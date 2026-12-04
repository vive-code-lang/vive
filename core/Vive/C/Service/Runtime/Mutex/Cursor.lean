-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Execute

/-!
# A single CPU turn of a held runtime mutex

The first turn tests the loop condition. Subsequent turns perform
one parsed update or select one branch. The last turn releases the
mutex with the saved result, or ends the process on failure.
-/
namespace Vive.C.Service.Runtime.Mutex

structure Cursor where
  frame : Frame
  body : Option Code

inductive Next where
  | more (cur : Cursor)
  | finish (ans : Result Outcome)

def Cursor.next (p : Program) : Cursor → Next
  | ⟨f,none⟩ =>
    if p.waiting f then .finish (.ok .waiting)
    else .more ⟨f,some p.body⟩
  | ⟨f,some .end_⟩ => .finish (.ok (.returned (p.reply f) f))
  | ⟨f,some (.put op tail)⟩ => match op.run f with
    | .error e => .finish (.error e)
    | .ok f' => .more ⟨f',some tail⟩
  | ⟨f,some (.choose b yes no)⟩ => .more ⟨f,some (if (b.eval f).truth then yes else no)⟩

def Cursor.value (p : Program) : Cursor → Result Outcome
  | ⟨f,none⟩ => p.run f
  | ⟨f,some body⟩ => (body.run f).map fun z => .returned (p.reply z) z

def Next.value (p : Program) : Next → Result Outcome
  | .more cur => cur.value p
  | .finish r => r

theorem Cursor.advance (p : Program) (cur : Cursor) : (cur.next p).value p = cur.value p := by
  rcases cur with ⟨f,_ | code⟩
  · cases h : p.waiting f <;> simp [next,value,Next.value,Program.run,h]
  · cases code with
    | end_ => rfl
    | put op k =>
      cases h : op.run f <;> simp [next,value,Next.value,Code.run,h,bind,Except.bind,Except.map]
    | choose b yes no => cases h : (b.eval f).truth <;> simp [next,value,Next.value,Code.run,h]

def height : Code → Nat
  | .end_ => 0
  | .put _ tail => height tail + 1
  | .choose _ yes no => max (height yes) (height no) + 1

def Cursor.size (p : Program) : Cursor → Nat
  | ⟨_,none⟩ => height p.body + 1
  | ⟨_,some b⟩ => height b

theorem Cursor.smaller (step : Cursor.next p a = .more b) : b.size p < a.size p := by
  rcases a with ⟨f,_ | code⟩
  · simp only [next] at step
    split at step <;> try contradiction
    cases step
    exact Nat.lt_succ_self _
  · cases code with
    | end_ => contradiction
    | put op more =>
      simp only [next] at step
      split at step <;> try contradiction
      cases step
      exact Nat.lt_succ_self _
    | choose test yes no =>
      cases step
      simp only [size,height]
      split <;> omega

end Vive.C.Service.Runtime.Mutex
