-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Execution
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

private def checkRule (graph : Checked) (names : List String) (mask : Mask) (facts : Thunk Shape)
    (i j : Instr) : Option (PLift (Rule graph names mask facts.get i j)) :=
  match i, j with
  | .ret x, .ret y => if h : x = y then some ⟨by subst y; exact .ret x⟩ else none
  | .fault, .fault => some ⟨.fault⟩
  | .step (.call name ts args ws) y n, r =>
    if h : name ∈ names ∧ exposed mask (.call name ts args ws) ∧ Arity graph name args ∧
        r = .step (.call name ts args ws) y n then
      some ⟨by rw [h.2.2.2]; exact .call h.1 h.2.1 h.2.2.1⟩
    else none
  | i,j => (checkLocal mask facts i j).map fun step => ⟨.local_ step.down⟩

private def omitted (a b : CheckedProc) : List Nat := Id.run do
  let mut slots := []
  for h : pc in [:a.code.size] do
    if let .step (.set d _) .. := a.code[pc] then
      if b.code[pc]? matches some (.jump _) then slots := d :: slots
  return slots

private def checkMask (a b : CheckedProc) : Option {m : Mask // Private m a} :=
  let xs := omitted a b
  let m := fun i => !xs.contains i
  if h : ∀ i ∈ xs, a.decl.args.length ≤ i ∧ a.decl.locals[i-a.decl.args.length]?.all (·.byteSource.isNone) then
    some ⟨m,fun i erased => h i (by simpa [m] using erased)⟩
  else none

/-- Share the optional source flow across all rewrites in this worker.
It is demanded when a rewrite needs a proof about an operand. -/
@[noinline] private def sourceRows (source : Program) (p : Checked) (a : CheckedProc) (plan : Thunk CallFrame.Plan) :=
  Thunk.mk fun _ => (Check.flowStates source a.decl a.code p.withoutErr plan.get).toOption.getD #[]

private def checkBody (p q : Checked) (names : List String) (source : Program)
    (plan : Thunk CallFrame.Plan) (inferred : plan.get = CallFrame.infer p) (name : String) :
    Except Failure (PLift (Covered source p q names name)) := do
  let issue := Composition.Failure.mk name none
  match left : p.findProc? name, right : q.findProc? name with
  | some a, some b =>
    if headers : Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf then
      let some mask := checkMask a b | throw (issue "removed write outside a vacant private local")
      if leaf : a.decl.nativeLeaf.isSome then
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let rows := sourceRows source p a plan
        let all ← checkEach pcs (P := Valid source p names mask a b) fun pc => do
          let bad := Composition.Failure.mk name (some pc)
          match l : a.code[pc]?, r : b.code[pc]? with
          | some i, some j =>
            let facts := Thunk.mk fun _ => Composition.factsAt p.records a.decl rows.get pc
            let some pair := checkRule p names mask facts i j
              | throw (bad "unproved operand, instruction or successor after optimization")
            have expected : facts.get = shapes source p a pc := by
              change Composition.factsAt p.records a.decl ((Check.flowStates source a.decl a.code p.withoutErr plan.get).toOption.getD #[]) pc = _
              rw [inferred]
              rfl
            return ⟨i,j,l,r,expected ▸ pair.down⟩
          | _,_ => throw (bad "missing instruction in linked or optimized worker")
        return ⟨a,b,left,right,⟨mask,mask.property,headers.1,headers.2,fun _ pc h =>
          all.down pc (((reachableFromRoots_exact found).2.1 pc).mpr h)⟩⟩
    throw (issue "frame or provider identity differs")
  | _,_ => throw (issue "missing linked or optimized worker")

def checkProjection (source : Program) (p q : Checked) (root : String) : Except Failure (Projection source p q root) := do
  let names := q.procs.map (·.decl.name)
  if ok : root ∈ names ∧ (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    let plan := Thunk.mk fun _ => CallFrame.infer p
    let all ← checkEach names (checkBody p q names source plan rfl)
    return ⟨names,ok.1,ok.2,all.down⟩
  throw ⟨root,none,"a local entry must appear in both graphs"⟩

end Vive.Compiler.Optimization
