-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Execution
import Vive.Compiler.Optimization.Borrows
import Vive.Compiler.Inspect

/-! Read the proposed workers, their parameters and the graph. Check the
remaining uses, erased operands and feasible continuations at each call. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility FrameOccupancy Correspondence
open Analysis.Reachable

abbrev Failure := Composition.Failure

private def checkEach {P : α → Prop} (xs : List α)
    (check : (x : α) → Except Failure (PLift (P x))) : Except Failure (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x :: xs =>
    let head ← check x
    let rest ← checkEach xs check
    return ⟨List.forall_mem_cons.mpr ⟨head.down,rest.down⟩⟩

private def checkRule (graph : Checked) (hints : ExitHints) (read : hints = Optimizer.silentReturns graph)
    (exit : Bool → Bool) (workers : List Worker) (mask : Hidden) (positions : Positions) (facts : Point) (i j : Instr) :
    Option (PLift (Rule exit graph workers mask positions facts i j)) :=
  match i, j with
  | .ret x, .ret y => if h : x = y ∧ exit x then some ⟨by rw [←h.1]; exact .ret x h.2⟩ else none
  | .fault, .fault => some ⟨.fault⟩
  | .step (.call name ts args ws) y n, .step (.call target other actual windows) yes no => do
    match found : workers.find? (·.name == target) with
    | none => none
    | some w =>
      if h : w.source = name ∧ other = ts ∧ actual = args then
        let src := Arm.mk ws y n
        let dst := Arm.mk windows yes no
        let valid ← invocation? graph hints read workers mask positions facts w (List.mem_of_find?_eq_some found) src dst ts args
        return ⟨by
          have selected := Rule.call (exit := exit) w src dst valid.down
          have named := List.find?_some found
          simp only [beq_iff_eq] at named
          obtain ⟨left,rfl,rfl⟩ := h
          simpa only [left,named,Arm.ins,src,dst] using selected⟩
      none
  | .step (.call name [] args []) y n,j => do
    let summary ← InlineAccess.expand? graph name args facts.shape.get.size
    if ready : Composition.Ready facts.records facts.shape.get summary.action then
      let step ← checkPlaces mask positions facts (.step summary.action y n) j
      return ⟨.inlined summary ready step.down⟩
    none
  | i,j => (checkPlaces mask positions facts i j).map fun step => ⟨.local_ step.down⟩

private def erased : Instr → Instr → Option Nat
  | .step (.set d _) ..,.jump _ | .step (.bin _ d ..) ..,.jump _ | .step (.select _ d ..) ..,.jump _
  | .step (.countZeros _ d _) ..,.jump _ | .step (.borrow d ..) ..,.jump _ | .step (.load d ..) ..,.jump _
  | .step (.scalar d (.project ..)) ..,.jump _ | .step (.scalar d (.copy _)) ..,.jump _ => some d
  | _,_ => none

/-- Propose different positions after each write. Each call, return and
ordinary instruction checks its own consequences in the proposed table. -/
@[noinline] private def differences (a b : CheckedProc) : Option (Array (Option Hidden)) := Id.run do
  let omitted := b.code.mapIdx fun i ins => (a.code[i]?).bind (erased · ins)
  if !omitted.any Option.isSome then return none
  let join := fun (s t : Hidden) => s ++ t.filter (!s.contains ·)
  let table := Analysis.forward b.code.size [] join fun pc m =>
    let i := b.code[pc]!
    let after := match omitted[pc]?.join,i with
      | some d,_ => m.insert d
      | none,.step op .. => updated m op
      | _,_ => m
    match i with
    | .step (.load d ..) y n | .step (.byteLoad d ..) y n => [(y,Hidden.reveal m d),(n,m)]
    | _ => i.successors.map (·,after)
  return table

private structure Shared where
  frames : Thunk CallFrame.Plan
  kept : Thunk CallFrame.Plan
  hints : ExitHints

private def shared (p : Checked) (mode : Assumptions) : Shared :=
  ⟨Thunk.mk (fun _ => CallFrame.infer p),preserved p mode,Optimizer.silentReturns p⟩

private def checkBody (p q : Checked) (workers : List Worker) (source : Scope)
    (cache : Shared) (calculated : cache = shared p source.mode) (w : Worker) :
    Except Failure (PLift (Covered source p q workers w)) := do
  let issue := Composition.Failure.mk w.source none
  match left : p.findProc? w.source, right : q.findProc? w.name with
  | some a, some b =>
    if headers : Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf then
      let masks := differences a b
      let positions := Flow.row masks
      if leaf : a.decl.nativeLeaf.isSome then
        return ⟨a,b,left,right,⟨positions,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges cache.hints p a b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let info := information source.program p a cache.frames cache.kept w.seed
        let all ← checkEach pcs (P := Valid source p workers w.seed positions a b) fun pc => do
          let bad := Composition.Failure.mk w.source (some pc)
          match l : a.code[pc]?, r : b.code[pc]? with
          | some i, some j =>
            let facts := info.site p.records a.decl pc
            have exit : cache.hints = Optimizer.silentReturns p := by rw [calculated]; rfl
            let some pair := checkRule p cache.hints exit (publishes cache.hints a (positions pc)) workers (positions pc) positions facts i j
              | throw (bad "unproved operand, instruction or successor after optimization")
            have expected : facts = shapes source p a pc w.seed := by simp only [facts,info,calculated,shared,shapes]
            return ⟨i,j,l,r,by simpa only [exit,expected] using pair.down⟩
          | _,_ => throw (bad "missing instruction in linked or optimized worker")
        return ⟨a,b,left,right,⟨positions,headers.1,headers.2,fun _ pc h =>
          all.down pc (((reachableFromRoots_exact found).2.1 pc).mpr (by rw [calculated]; exact h))⟩⟩
    throw (issue "frame or provider identity differs")
  | _,_ => throw (issue "missing linked or optimized worker")

def checkProjection (source : Scope) (p q : Checked) (root : String) (choices : List Worker := []) :
    Except Failure (Projection source p q root) := do
  let workers := q.procs.map fun proc =>
    (choices.find? (·.name == proc.decl.name)).getD (.ordinary proc.decl.name)
  if ok : Worker.ordinary root ∈ workers ∧ (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    let cache := shared p source.mode
    let all ← checkEach workers (checkBody p q workers source cache rfl)
    return ⟨workers,ok.1,ok.2,all.down⟩
  throw ⟨root,none,"a local entry must appear in both graphs"⟩

end Vive.Compiler.Optimization
