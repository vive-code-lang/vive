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
    (exit : Bool → Bool) (workers : List Worker) (mask : Mask) (facts : Point) (i j : Instr) :
    Option (PLift (Rule exit graph workers mask facts i j)) :=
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
        let valid ← invocation? graph hints read workers mask facts w (List.mem_of_find?_eq_some found) src dst ts args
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
      let step ← checkPlaces mask facts (.step summary.action y n) j
      return ⟨.inlined summary ready step.down⟩
    none
  | i,j => (checkPlaces mask facts i j).map fun step => ⟨.local_ step.down⟩

private def omitted (a b : CheckedProc) : List Nat := Id.run do
  let mut slots := []
  for h : pc in [:a.code.size] do
    if b.code[pc]? matches some (.jump _) then
      match a.code[pc] with
      | .step (.set d _) .. | .step (.bin _ d ..) .. | .step (.select _ d ..) ..
      | .step (.countZeros _ d _) .. | .step (.borrow d ..) .. | .step (.load d ..) ..
      | .step (.scalar d (.project ..)) .. | .step (.scalar d (.copy _)) .. => slots := d :: slots
      | _ => pure ()
  return slots

private def checkMask (a b : CheckedProc) : Option {m : Mask // Private m a} :=
  let xs := omitted a b
  let m := fun i => !xs.contains i
  if h : ∀ i ∈ xs, a.decl.args.length ≤ i ∧ a.decl.locals[i-a.decl.args.length]?.all (·.byteSource.isNone) then
    some ⟨m,fun i erased => h i (by simpa [m] using erased)⟩
  else none

private structure Shared where
  frames : Thunk CallFrame.Plan
  kept : Thunk CallFrame.Plan
  hints : ExitHints

private def shared (p : Checked) : Shared :=
  ⟨Thunk.mk (fun _ => CallFrame.infer p),preserved p,Optimizer.silentReturns p⟩

private def checkBody (p q : Checked) (workers : List Worker) (source : Program)
    (cache : Shared) (calculated : cache = shared p) (w : Worker) :
    Except Failure (PLift (Covered source p q workers w)) := do
  let issue := Composition.Failure.mk w.source none
  match left : p.findProc? w.source, right : q.findProc? w.name with
  | some a, some b =>
    if headers : Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf then
      let some mask := checkMask a b | throw (issue "removed write outside a vacant private local")
      if leaf : a.decl.nativeLeaf.isSome then
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges cache.hints p a b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let info := information source p a cache.frames cache.kept w.seed
        let all ← checkEach pcs (P := Valid source p workers w.seed mask a b) fun pc => do
          let bad := Composition.Failure.mk w.source (some pc)
          match l : a.code[pc]?, r : b.code[pc]? with
          | some i, some j =>
            let facts := info.site p.records a.decl pc
            have exit : cache.hints = Optimizer.silentReturns p := by rw [calculated]; rfl
            let some pair := checkRule p cache.hints exit (accepts cache.hints a) workers mask facts i j
              | throw (bad "unproved operand, instruction or successor after optimization")
            have expected : facts = shapes source p a pc w.seed := by simp only [facts,info,calculated,shared,shapes]
            return ⟨i,j,l,r,by simpa only [exit,expected] using pair.down⟩
          | _,_ => throw (bad "missing instruction in linked or optimized worker")
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun _ pc h =>
          all.down pc (((reachableFromRoots_exact found).2.1 pc).mpr (by rw [calculated]; exact h))⟩⟩
    throw (issue "frame or provider identity differs")
  | _,_ => throw (issue "missing linked or optimized worker")

def checkProjection (source : Program) (p q : Checked) (root : String) (choices : List Worker := []) :
    Except Failure (Projection source p q root) := do
  let workers := q.procs.map fun proc =>
    (choices.find? (·.name == proc.decl.name)).getD (.ordinary proc.decl.name)
  if ok : Worker.ordinary root ∈ workers ∧ (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    let cache := shared p
    let all ← checkEach workers (checkBody p q workers source cache rfl)
    return ⟨workers,ok.1,ok.2,all.down⟩
  throw ⟨root,none,"a local entry must appear in both graphs"⟩

end Vive.Compiler.Optimization
