-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution

/-! Identify the resident returned by the checked deque read chain. -/
namespace Vive.Core.Reference.DequeRead
open Machine

@[match_pattern] private def wrapCode : List Instr :=
  [.step (.cmp .lt (.reg 0) (.reg 1)) 1 3,
   .step (.set 0 (.reg 0)) 2 2, .ret true,
   .step (.bin .sub 0 (.reg 0) (.reg 1)) 4 4, .ret true]

@[match_pattern] private def getCode (wrap : String) : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,
   .step (.slen 4 3) 2 2,
   .step (.cmp .lt (.reg 1) (.reg 4)) 3 10,
   .step (.scap 5 3) 4 4,
   .step (.scalar 6 (.project 0 ⟨true,[1]⟩)) 5 5,
   .step (.bin .add 6 (.reg 6) (.reg 1)) 6 6,
   .step (.call wrap [] [6,5] []) 7 7,
   .step (.borrowCell 2 3 (.reg 6)) 11 12,
   .ret true, .ret false,
   .step (.endLoans [3]) 9 9, .step (.endLoans [3]) 8 8, .step (.endLoans [3]) 9 9]

@[match_pattern] private def frontCode (get : String) (types : List Ty) : List Instr :=
  [.step (.set 2 (.lit 0)) 1 1, .step (.call get types [0,2,1] []) 2 3, .ret true, .ret false]

private def word (x : UInt64) : Option Value := some (.word x)
private def wrapped (x cap : UInt64) : UInt64 := if x < cap then x else x - cap

private theorem wrap_exec (shape : proc.code.toList = wrapCode) (empty : VacantLocals proc 0)
    (x cap : UInt64) :
    exec p policy 3 (frame proc #[word x,word cap]) [] m =
      .ok (.returned true #[word (wrapped x cap), word cap], m) := by
  have op (i : Nat) : proc.code[i]? = wrapCode[i]? := by rw [← Array.getElem?_toList,shape]
  rw [frame,entry_vacant_locals empty]
  by_cases h : x < cap <;>
    simp [exec,advance,op,wrapCode,runOp,readArg,liveAt,word,IR.Cmp.eval,IR.Bin.eval,wrapped,h,
      bind,Except.bind,pure,Except.pure] <;> rfl

structure Ring where
  len : Nat
  cells : Array (Option Value)
  head : UInt64

def Ring.view (q : Ring) : Option Value :=
  some (.reference (.record [.indexed q.len q.cells, .word q.head]))

private def Ring.storage (q : Ring) : Option Value := some (.reference (.indexed q.len q.cells))
private def Ring.bucket (q : Ring) (i : UInt64) := wrapped (q.head + i) q.cells.size.toUInt64

def Ring.item (q : Ring) (i : UInt64) : Option Value :=
  if i.toNat < q.len then q.cells[(q.head.toNat + i.toNat) % q.cells.size]?.join else none

def Ring.bounded (q : Ring) : Prop :=
  q.len ≤ q.cells.size ∧ q.cells.size ≤ 2^63 ∧ (q.len = 0 ∨ q.head.toNat < q.cells.size)

private theorem Ring.modulo (q : Ring) (valid : q.bounded) (inside : i.toNat < q.len) :
    (q.bucket i).toNat = (q.head.toNat + i.toNat) % q.cells.size := by
  obtain ⟨extent,bound,head⟩ := valid
  have size : q.cells.size.toUInt64.toNat = q.cells.size :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have sum : (q.head + i).toNat = q.head.toNat + i.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  unfold bucket wrapped
  split
  · rename_i small
    rw [UInt64.lt_iff_toNat_lt,size,sum] at small
    rw [sum,Nat.mod_eq_of_lt small]
  · rename_i big
    have le : q.cells.size.toUInt64 ≤ q.head + i := by
      rw [UInt64.lt_iff_toNat_lt] at big
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt big)
    rw [UInt64.toNat_sub_of_le _ _ le, sum,size]
    rw [UInt64.le_iff_toNat_le,size,sum] at le
    rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)]

private abbrev run (p : Checked) (policy : RunPolicy) (proc : CheckedProc) (mem : Memory)
    (fuel pc : Nat) (s : Slots) := exec p policy fuel ⟨proc,pc,s⟩ [] mem

private theorem next (site : proc.code[pc]? = some (.step op yes no))
    (ran : runOp policy s mem op = .ok ⟨ok,t,mem⟩) :
    run p policy proc mem (n+1) pc s = run p policy proc mem n (if ok then yes else no) t := by
  have advanceOK : advance p policy ⟨proc,pc,s⟩ [] mem =
      .ok (.next ⟨proc,if ok then yes else no,t⟩ [] mem) := by
    cases op <;> first | contradiction | simp [advance,site,ran,bind,Except.bind,pure,Except.pure]
  simp [run,exec,advanceOK,bind,Except.bind]

private theorem stop (site : proc.code[pc]? = some (.ret ok)) :
    run p policy proc mem (n+1) pc s = .ok (.returned ok s,mem) := by
  simp [run,exec,advance,site,bind,Except.bind,pure,Except.pure]

def Ring.getArgs (q : Ring) (i : UInt64) : Slots := #[q.view,word i,none]

private def Ring.work (q : Ring) (i : UInt64) (item cells len cap pos : Option Value := none) : Slots :=
  #[q.view,word i,item,cells,len,cap,pos]

def Ring.final (q : Ring) (i : UInt64) : Slots :=
  let n := word q.len.toUInt64
  if i.toNat < q.len then
    q.work i ((q.item i).map .reference) none n (word q.cells.size.toUInt64) (word (q.bucket i))
  else q.work i none none n

private theorem prelude (shape : proc.code.toList = getCode wrap)
    (empty : VacantLocals proc 4) (q : Ring) (valid : q.bounded) (i : UInt64) :
    exec p policy 13 (frame proc (q.getArgs i)) [] mem =
    run p policy proc mem 10 (if i.toNat < q.len then 3 else 10) (q.work i none q.storage (word q.len.toUInt64)) := by
  have op (n : Nat) : proc.code[n]? = (getCode wrap)[n]? := by rw [← Array.getElem?_toList,shape]
  have cmp : (IR.Cmp.lt.eval i q.len.toUInt64) = decide (i.toNat < q.len) := by
    apply decide_eq_decide.mpr
    apply UInt64.lt_ofNat_iff
    unfold Ring.bounded at valid
    unfold UInt64.size
    omega
  let a := q.work i none q.storage
  let b := q.work i none q.storage (word q.len.toUInt64)
  rw [frame,entry_vacant_locals empty]
  calc
    run p policy proc mem 13 0 (q.work i) = run p policy proc mem 12 1 a :=
      next (ok := true) (op 0) rfl
    _ = run p policy proc mem 11 2 b := next (ok := true) (op 1) rfl
    _ = run p policy proc mem 10 (if IR.Cmp.lt.eval i q.len.toUInt64 then 3 else 10) b := next (op 2) rfl
    _ = _ := by simp [cmp,b]

private theorem call (site : proc.code[pc]? = some (.step (.call name types args []) yes no))
    (resolved : findProc p name = .ok callee) (localBody : callee.decl.nativeLeaf.isSome = false)
    (gathered : (args.map fun j => s[j]!).toArray = inputs)
    (done : exec p policy fuel (frame callee inputs) [] mem = .ok (.returned ok values,mem))
    (restored : restoreArgs (moveArgs s args) args values = out) :
    ∃ unused, run p policy proc mem (fuel + 1 + extra) pc s =
      run p policy proc mem (unused + extra) (if ok then yes else no) out := by
  rw [← gathered] at done
  obtain ⟨unused,_,resume⟩ := ParallelReturn.whole_argument_call_exec
    (arm := ⟨name,args,[]⟩) ⟨proc,pc,s⟩ site callee resolved localBody fuel mem (.returned ok values) mem done []
  exact ⟨unused,restored ▸ resume extra⟩

private def Ring.probe (q : Ring) (i : UInt64) (pos : Option Value := none) : Slots :=
  q.work i none q.storage (word q.len.toUInt64) (word q.cells.size.toUInt64) pos

private theorem reach_probe (shape : proc.code.toList = getCode name) (resolved : findProc p name = .ok wrap)
    (ordinary : wrap.decl.nativeLeaf.isSome = false)
    (worker : wrap.code.toList = wrapCode) (empty : VacantLocals wrap 0) (q : Ring) (i : UInt64) :
    ∃ unused, run p policy proc mem 10 3 (q.work i none q.storage (word q.len.toUInt64)) =
      run p policy proc mem (unused+3) 7 (q.probe i (word (q.bucket i))) := by
  have op (n : Nat) : proc.code[n]? = (getCode name)[n]? := by rw [← Array.getElem?_toList,shape]
  have before : run p policy proc mem 10 3 (q.work i none q.storage (word q.len.toUInt64)) =
      run p policy proc mem 7 6 (q.probe i (word (q.head+i))) := calc
    _ = run p policy proc mem 9 4 (q.probe i) := next (ok := true) (op 3) rfl
    _ = run p policy proc mem 8 5 (q.probe i (word q.head)) := next (ok := true) (op 4) rfl
    _ = _ := next (ok := true) (op 5) rfl
  rw [before]
  have done := wrap_exec (p := p) (policy := policy) (m := mem) worker empty (q.head+i) q.cells.size.toUInt64
  exact call (s := q.probe i (word (q.head+i))) (out := q.probe i (word (q.bucket i)))
    (inputs := #[word (q.head + i),word q.cells.size.toUInt64])
    (extra := 3) (op 6) resolved ordinary rfl done rfl

private theorem finish_probe (shape : proc.code.toList = getCode name) (q : Ring)
    (valid : q.bounded) (i : UInt64) (inside : i.toNat < q.len) (extra : Nat) :
    run p policy proc mem (extra+3) 7 (q.probe i (word (q.bucket i))) =
      .ok (.returned (q.item i).isSome (q.final i), mem) := by
  have op (n : Nat) : proc.code[n]? = (getCode name)[n]? := by rw [← Array.getElem?_toList,shape]
  have read : q.cells[(q.bucket i).toNat]?.join = q.item i := by rw [q.modulo valid inside, Ring.item, if_pos inside]
  let start := q.probe i (word (q.bucket i))
  let out := q.work i ((q.item i).map .reference) q.storage (word q.len.toUInt64)
    (word q.cells.size.toUInt64) (word (q.bucket i))
  have fetched : runOp policy start mem (.borrowCell 2 3 (.reg 6)) =
      .ok ⟨(q.item i).isSome,out,mem⟩ := by
    change (match q.cells[(q.bucket i).toNat]?.join with
      | some v => Except.ok (Effect.mk true (start.set! 2 (some (.reference v))) mem)
      | _ => .ok ⟨false,start,mem⟩) = _
    rw [read]
    unfold out
    cases q.item i <;> rfl
  have clear : runOp policy out mem (.endLoans [3]) = .ok ⟨true,q.final i,mem⟩ := by
    rw [Ring.final, if_pos inside]; rfl
  calc
    _ = run p policy proc mem (extra+2) (if (q.item i).isSome then 11 else 12) out := next (op 7) fetched
    _ = _ := by
      cases (q.item i).isSome
      · exact (next (op 12) clear).trans (stop (op 9))
      · exact (next (op 11) clear).trans (stop (op 8))

private theorem get_exec (shape : proc.code.toList = getCode name) (empty : VacantLocals proc 4)
    (resolved : findProc p name = .ok wrap) (ordinary : wrap.decl.nativeLeaf.isSome = false)
    (worker : wrap.code.toList = wrapCode) (locals : VacantLocals wrap 0)
    (q : Ring) (valid : q.bounded) (i : UInt64) :
    exec p policy 13 (frame proc (q.getArgs i)) [] mem =
      .ok (.returned (q.item i).isSome (q.final i), mem) := by
  rw [prelude shape empty q valid]
  split
  · rename_i inside
    obtain ⟨unused,resumed⟩ := reach_probe (policy := policy) (mem := mem) shape resolved ordinary worker locals q i
    rw [resumed]
    exact finish_probe shape q valid i inside unused
  · rename_i outside
    have op (n : Nat) : proc.code[n]? = (getCode name)[n]? := by rw [← Array.getElem?_toList,shape]
    rw [Ring.item, if_neg outside, Ring.final, if_neg outside]
    calc
      _ = run p policy proc mem 9 9 (q.work i none none (word q.len.toUInt64)) := next (ok := true) (op 10) rfl
      _ = _ := stop (op 9)

def Ring.frontArgs (q : Ring) : Slots := #[q.view,none]

def Ring.frontSlots (q : Ring) : Slots := #[q.view,(q.item 0).map .reference,word 0]

private theorem front_exec {get : CheckedProc} (shape : proc.code.toList = frontCode name types)
    (empty : VacantLocals proc 1) (resolved : findProc p name = .ok get)
    (ordinary : get.decl.nativeLeaf.isSome = false) (q : Ring)
    (read : exec p policy 13 (frame get (q.getArgs 0)) [] mem =
      .ok (.returned (q.item 0).isSome (q.final 0),mem)) :
    exec p policy 16 (frame proc q.frontArgs) [] mem =
      .ok (.returned (q.item 0).isSome q.frontSlots,mem) := by
  have op (n : Nat) : proc.code[n]? = (frontCode name types)[n]? := by rw [← Array.getElem?_toList,shape]
  let before : Slots := #[q.view,none,word 0]
  have restored : restoreArgs (moveArgs before [0,2,1]) [0,2,1] (q.final 0) = q.frontSlots := by
    unfold Ring.final
    split
    · rfl
    · rename_i outside
      rw [Ring.frontSlots,Ring.item,if_neg outside]; rfl
  obtain ⟨unused,resumed⟩ := call (extra := 1) (s := before) (inputs := q.getArgs 0)
    (op 1) resolved ordinary rfl read restored
  rw [frame,entry_vacant_locals empty]
  calc
    run p policy proc mem 16 0 #[q.view,none,none] = run p policy proc mem 15 1 before :=
      next (ok := true) (op 0) rfl
    _ = run p policy proc mem (unused+1) (if (q.item 0).isSome then 2 else 3) q.frontSlots := resumed
    _ = _ := by
      cases (q.item 0).isSome
      · exact stop (op 3)
      · exact stop (op 2)

private def Get (p : Checked) (proc : CheckedProc) : Prop :=
  ∀ policy mem (q : Ring), q.bounded → ∀ i, exec p policy 13 (frame proc (q.getArgs i)) [] mem =
      .ok (.returned (q.item i).isSome (q.final i),mem)

private def certifyGet? (p : Checked) (proc : CheckedProc) : Option (PLift (Get p proc)) := do
  match shape : proc.code.toList with
  | getCode name =>
    match resolved : findProc p name with
    | .error _ => none
    | .ok wrap =>
      match worker : wrap.code.toList with
      | wrapCode =>
        if locals : VacantLocals proc 4 ∧ VacantLocals wrap 0 ∧ wrap.decl.nativeLeaf.isSome = false then
          return ⟨fun _ _ q valid i => get_exec shape locals.1 resolved locals.2.2 worker locals.2.1 q valid i⟩
        none
      | _ => none
  | _ => none

inductive Read where
  | get | front
  deriving DecidableEq, Repr

def Read.steps : Read → Nat | .get => 13 | .front => 16

def Read.args (q : Ring) (i : UInt64) : Read → Slots
  | .get => q.getArgs i | .front => q.frontArgs

def Read.result (q : Ring) (i : UInt64) : Read → Stop
  | .get => .returned (q.item i).isSome (q.final i)
  | .front => .returned (q.item 0).isSome q.frontSlots

structure Certificate (p : Checked) (name : String) where
  proc : CheckedProc
  resolved : findProc p name = .ok proc
  kind : Read
  exact : ∀ policy mem (q : Ring), q.bounded → ∀ i,
    exec p policy kind.steps (frame proc (kind.args q i)) [] mem = .ok (kind.result q i,mem)

private theorem more_fuel (done : exec p policy n f stack mem = .ok result) (enough : n ≤ fuel) :
    exec p policy fuel f stack mem = .ok result := by
  induction n generalizing f stack mem fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨step,advanced,rest⟩ := Result.bind_ok done
      rw [exec,advanced]
      cases step <;> first | exact rest | exact ih rest (by omega)

/-- The real machine returns the logical resident, or refuses exactly when
    the index is outside the length or the selected cell is vacant. Its
    entire physical frame is determined and memory stays unchanged. -/
theorem execute (cert : Certificate p name) (q : Ring) (bounded : q.bounded) (i : UInt64)
    (enough : cert.kind.steps ≤ fuel) :
    exec p policy fuel (frame cert.proc (cert.kind.args q i)) [] mem = .ok (cert.kind.result q i,mem) :=
  more_fuel (cert.exact policy mem q bounded i) enough

/-- Recognize the lowered instructions and resolve the actual callees.
    Procedure names and generic type arguments need not be fixed. -/
def certify? (p : Checked) (name : String) : Option (Certificate p name) := do
  match resolved : findProc p name with
  | .error _ => none
  | .ok proc =>
    if let some read := certifyGet? p proc then return ⟨proc,resolved,.get,read.down⟩
    match shape : proc.code.toList with
    | frontCode worker _ =>
      match target : findProc p worker with
      | .error _ => none
      | .ok callee =>
        let read ← certifyGet? p callee
        if locals : VacantLocals proc 1 ∧ callee.decl.nativeLeaf.isSome = false then
          return ⟨proc,resolved,.front,fun policy mem q valid _ =>
            front_exec shape locals.1 target locals.2 q (read.down policy mem q valid 0)⟩
        none
    | _ => none

end Vive.Core.Reference.DequeRead
