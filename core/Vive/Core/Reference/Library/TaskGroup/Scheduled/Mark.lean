-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Replay
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Wire

/-! Observed synchronization points of a task dispatcher. Internal
    value operations and unsuccessful lock attempts contribute
    no mark. Claims and fills use their actual operand values. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

inductive Mark where
  | acquired (key : UInt64) (v : Value)
  | malformed (key : UInt64)
  | returned (key : UInt64) (v : Value)
  | retain (key : UInt64)
  | release (key : UInt64)
  | atomic (e : Cancellation.Event)
  | claim (pool : Nat) (index : UInt64) (ok : Bool)
  | fill (pool : Nat) (index : UInt64) (v : Value)
  | other

def readFull : Option Value → Option Value
  | some (.buffer 1 xs) => match xs.toList with | [v] => some v | _ => none
  | _ => none

theorem readFull_eq : readFull (some (SharedCell.full value)) = some value := rfl

theorem readFull_sound (seen : readFull got = some v) : got = some (SharedCell.full v) := by
  unfold readFull at seen
  split at seen
  · rename_i xs
    split at seen
    · rename_i one eq
      cases seen
      have a : xs = #[v] := Array.toList_inj.mp eq
      rw [a]; rfl
    · contradiction
  · contradiction

def takeMark (id_ : UInt64) (got : Option Value) := (readFull got).elim (.malformed id_) (Mark.acquired id_)

def Notice.marks : Notice x → List Mark
  | .acquire key ok slots => if ok then [takeMark key slots[2]!] else []
  | .unlock key value ok _ => if ok then [.returned key value] else []
  | .retain key .. => [.retain key]
  | .release key .. => [.release key]
  | .read key _ slots => match slots[1]! with
    | some (.word w) => [.atomic (.load key w)]
    | _ => [.other]
  | .atomic event _ => [.atomic event]

def reported (x : Exchange) := (notice? x).elim [Mark.other] Notice.marks

def instruction (op : Op) (s : Slots) (out : Effect) : List Mark :=
  if Interleaving.CallTree.portable op then [] else
  match op with
  | .joinStart => []
  | .drop i => if (readArg s (.reg i)).isOk then [] else [.other]
  | .destination (.claim _ view arg) =>
    match Reference.arena s view,readArg s arg with
    | .ok pool,.ok index => [.claim pool index out.ok]
    | _,_ => [.other]
  | .destination (.fill view ticket item) =>
    match Reference.arena s view,readArg s (.reg ticket),liveAt s item with
    | .ok pool,.ok index,.ok v => [.fill pool index v]
    | _,_,_ => [.other]
  | _ => [.other]

theorem dropWord (has : readArg s (.reg i) = .ok w)
    (step : Interleaving.CallTree.Change policy decl s m (.drop i) out) :
    out = ⟨true,s.set! i none,m⟩ ∧ instruction (.drop i) s out = [] := by
  refine ⟨?_,by dsimp only [instruction]; rw [has]; rfl⟩
  obtain ⟨val,where_,check⟩ := Result.bind_ok has
  cases val <;> try contradiction
  cases step with
  | value raw =>
    simp [runOp,where_,bind,Except.bind,pure,Except.pure,Reference.release] at raw
    exact raw.symm
  | denied no => cases no
  | scheduled no _ => cases no

def observe : Observe Mark where
  operation op s _ out := instruction op s out
  answer decl args _ out := match decl.nativeLeaf with
    | some (.external name) => reported ⟨.external name,args,out.ok,out.slots⟩
    | _ => [.other]

theorem quiet : Interleaving.CallTree.Quiet observe := by
  intro op slots m out h
  dsimp only [observe,instruction]
  rw [if_pos h]

abbrev run (d : Driver σ) (p) (policy) (q) (args) := Eval observe d p policy (Machine.frame q args)
abbrev port (d : Driver σ) := Interleaving.CallTree.port d observe

/-- The oracle of completed hosted replies, indexed by the selected
    native leaf and retaining its real before-and-after host state. -/
def oracle (d : Driver σ) : Provider.Oracle σ :=
  fun leaf args m h out k => ∃ decl, decl.nativeLeaf = some leaf ∧ d decl args m h = .ok (some out,k)

theorem real (t : port d (.external name) args m h out k) :
    (∃ original before raw after, oracle d (.external name) args original before raw after ∧
      out = Interleaving.CallTree.onto m raw) ∧ k = h ++ reported ⟨.external name,args,out.ok,out.slots⟩ := by
  obtain ⟨decl,orig,before,raw,after,found,reply,rfl,rfl⟩ := t
  exact ⟨⟨orig,before,raw,after,⟨decl,found,reply⟩,rfl⟩,by simp [observe,found,Interleaving.CallTree.onto]⟩

theorem publication {o : Observe α} (abi : Provider.Supplies p (oracle d) Dialogue.Published) :
    Provider.Supplies p (Interleaving.CallTree.port d o) Dialogue.Published := by
  intro n q leaf found native args m h out k t
  obtain ⟨decl,orig,before,raw,after,body,reply,rfl,_⟩ := t
  exact abi n q leaf found native args orig before raw after ⟨decl,body,reply⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
