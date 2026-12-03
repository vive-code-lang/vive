-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Execution
import Vive.Compiler.Optimization.Borrows
import Vive.Compiler.Inspect

/-! The optimizer supplies only the candidate graph. This reader finds the
private slots whose assignments disappeared and independently checks the
remaining uses, the erased operands and both continuations of each call. -/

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

private def checkRule (graph : Checked) (workers : List Worker) (mask : Mask) (facts : Point)
    (i j : Instr) : Option (PLift (Rule graph workers mask facts i j)) :=
  match i, j with
  | .ret x, .ret y => if h : x = y then some ⟨by subst y; exact .ret x⟩ else none
  | .fault, .fault => some ⟨.fault⟩
  | .step (.call name ts args ws) y n, .step (.call target other actual windows) yes no => do
    match found : workers.find? (·.name == target) with
    | none => none
    | some w =>
      if h : w.source = name ∧ other = ts ∧ actual = args ∧ windows = ws ∧ yes = y ∧ no = n then
        if ok : exposed mask (.call w.source ts args ws) ∧ Arity graph w.source args then
          let entry ← w.check facts args ws
          return ⟨by
            have selected := Rule.call (yes := y) (no := n) w (List.mem_of_find?_eq_some found) ok.1 ok.2 entry.down
            have dst := List.find?_some found
            simp only [beq_iff_eq] at dst
            obtain ⟨src,rfl,rfl,rfl,rfl,rfl⟩ := h
            simpa only [src,dst] using selected⟩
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

private def checkBody (p q : Checked) (workers : List Worker) (source : Program)
    (plan : Thunk CallFrame.Plan) (inferred : plan = Thunk.mk (fun _ => CallFrame.infer p))
    (kept : Thunk CallFrame.Plan) (retains : kept = preserved p) (w : Worker) :
    Except Failure (PLift (Covered source p q workers w)) := do
  let issue := Composition.Failure.mk w.source none
  match left : p.findProc? w.source, right : q.findProc? w.name with
  | some a, some b =>
    if headers : Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf then
      let some mask := checkMask a b | throw (issue "removed write outside a vacant private local")
      if leaf : a.decl.nativeLeaf.isSome then
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let info := information source p a plan kept w.seed
        let all ← checkEach pcs (P := Valid source p workers w.seed mask a b) fun pc => do
          let bad := Composition.Failure.mk w.source (some pc)
          match l : a.code[pc]?, r : b.code[pc]? with
          | some i, some j =>
            let facts := info.site p.records a.decl pc
            let some pair := checkRule p workers mask facts i j
              | throw (bad "unproved operand, instruction or successor after optimization")
            have expected : facts = shapes source p a pc w.seed := by simp only [facts,info,inferred,retains,shapes]
            return ⟨i,j,l,r,expected ▸ pair.down⟩
          | _,_ => throw (bad "missing instruction in linked or optimized worker")
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun _ pc h =>
          all.down pc (((reachableFromRoots_exact found).2.1 pc).mpr h)⟩⟩
    throw (issue "frame or provider identity differs")
  | _,_ => throw (issue "missing linked or optimized worker")

def checkProjection (source : Program) (p q : Checked) (root : String) (choices : List Worker := []) :
    Except Failure (Projection source p q root) := do
  let workers := q.procs.map fun proc =>
    (choices.find? (·.name == proc.decl.name)).getD (.ordinary proc.decl.name)
  if ok : Worker.ordinary root ∈ workers ∧ (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    let plan := Thunk.mk fun _ => CallFrame.infer p
    let kept := preserved p
    let all ← checkEach workers (checkBody p q workers source plan rfl kept rfl)
    return ⟨workers,ok.1,ok.2,all.down⟩
  throw ⟨root,none,"a local entry must appear in both graphs"⟩

end Vive.Compiler.Optimization
