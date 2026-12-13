-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Loop
import Vive.Core.Reference.Library.ByteCopy.Round
import Vive.Core.Reference.Library.Call

/-! A byte vector retains its exact logical length and capacity and
    initializes its aligned backing with a copy of every input byte. -/
namespace Vive.Core.Reference.Library.ByteCopy

namespace Vector
variable {r : Request} {q : CheckedProc} {p : Checked}
def slots (r : Request) (dst cap size : Option Value) : Slots :=
  #[Bytes.view r.view,none,size,cap,dst,none,none,none,none]
def start (r : Request) := slots r none none none
def measured (r : Request) := slots r none none (word r.count)
def settled (r : Request) := slots r none (Round.out r) (word r.count)
def placed (r : Request) := slots r (Mode.vector.prefix_ r 0) (word (Round.capacity r).toUInt64) (word r.count)
def refilled (r : Request) := slots r none (word (Round.capacity r).toUInt64) (word r.count)
def cap_ (r : Request) := Reference.request r.policy r.mem (Round.capacity r)
def output (r : Request) := (spec .vector r).out
abbrev after (r : Request) := mem .vector r
abbrev tag (r : Request) := (Mode.vector.result r).1
private theorem req (raw : Round.accepted r) : Mode.vector.result r=cap_ r := if_pos (of_decide_eq_true raw)
private theorem opened : runOp r.policy (start r) r.mem (.len 2 0)=.ok ⟨true,measured r,r.mem⟩ := rfl
private theorem allocated (raw : Round.accepted r) (reply : tag r=ok) :
    runOp r.policy (settled r) r.mem (.init 4 (.reg 3))=.ok ⟨ok,if ok then placed r else settled r,after r⟩ := by
  have e : Reference.request r.policy r.mem (Round.capacity r)=(ok,after r) := by
    change cap_ r=(ok,(Mode.vector.result r).2)
    rw [←reply]; exact (req raw).symm
  have got : settled r=refilled r := by simp only [settled,Round.out,raw,↓reduceIte]; rfl
  rw [got]
  have count : readArg (refilled r) (.reg 3)=.ok (Round.capacity r).toUInt64 := rfl
  simp only [runOp,count,Round.fit r raw,e,bind,Except.bind,pure,Except.pure]
  cases ok <;> rfl
private theorem beginLoop (b : Shape q .vector name) :
    run p r.policy q (after r) (n+3) 3 (placed r)=
      Machine.exec p r.policy n (started .vector r q 0 none) [] (after r) := by
  let counted := (placed r).set! 5 (word r.count)
  have length : runOp r.policy (placed r) (after r) (.len 5 0)=.ok ⟨true,counted,after r⟩ := rfl
  have initial : runOp r.policy counted (after r) (.set 7 (.lit 0))=
      .ok ⟨true,Mode.vector.header r 0 none,after r⟩ := rfl
  exact (jump (b.site 3)).trans ((step (b.site 6) length).trans (step (b.site 7) initial))
private theorem denied (b : Shape q .vector name) (reply : tag r=false) :
    Returns p r.policy 1 ⟨q,5,settled r⟩ (after r) false (output r) (after r) := by
  refine ⟨_,ret (b.site 5),?_⟩
  unfold output spec
  simp only [show (Mode.vector.result r).1=false from reply]; rfl
private theorem body (b : Shape q .vector name) :
    Returns p r.policy (7+6*r.len) ⟨q,if Round.accepted r then 2 else 5,settled r⟩ r.mem (tag r) (output r) (after r) := by
  by_cases raw : Round.accepted r
  · rw [if_pos raw]
    cases reply : tag r
    · exact ((denied b reply).before (step (b.site 2) (allocated raw reply))).extend (by omega)
    · have a := loop (i:=0) (last:=none) (p:=p) (r:=r) b r.len (Nat.zero_add _)
      have ran := a.before ((step (b.site 2) (allocated raw reply)).trans (beginLoop b))
      have packed_ : output r=args .vector r (Mode.vector.out r) := by unfold output spec; simp only [show (Mode.vector.result r).1=true from reply,↓reduceIte]
      rw [packed_]; exact ran.extend (by change (3+6*r.len)+3+1≤_; omega)
  · have e : Mode.vector.result r=(false,r.mem) := if_neg (fun h => raw (decide_eq_true h))
    have reply : tag r=false := congrArg Prod.fst e
    have mem_ : after r=r.mem := congrArg Prod.snd e
    rw [if_neg raw,reply,←mem_]; exact (denied b reply).extend (by omega)
abbrev Target (p : Checked) := Library.Worker p (Adapter.Implementation Round.spec p)
def worker (t : Target p) (b : Shape q .vector t.name) : Adapter.Implementation (spec .vector) p q where
  cost := ⟨t.cert.cost.fixed+9,6⟩
  executes r := by
    have round := t.cert.executes r
    have pass : ([2,3].map fun i => (measured r)[i]!).toArray=(Round.spec r).args := rfl
    have restore : restoreArgs (moveArgs (measured r) [2,3]) [2,3] (Round.spec r).out = settled r := rfl
    have call_ := t.call (b.site 1) pass round (Nat.le_refl 2) restore (body (r:=r) b)
    have done := call_.before (step (b.site 0) opened)
    change Returns _ _ (t.cert.cost.fixed+9+6*r.len) (Machine.frame q (args .vector r none)) _ _ _ _
    rw [Machine.frame,entry_vacant_locals b.vacant]
    exact done.extend (by change t.cert.cost.fixed+1+(7+6*r.len)+1≤_; omega)
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec .vector) p q) := do
  let t ← Library.Worker.find? p q 1 (Round.read? p)
  let b ← body? q (code t.name .vector) 7
  return worker t b.down
end Vector

end Vive.Core.Reference.Library.ByteCopy
