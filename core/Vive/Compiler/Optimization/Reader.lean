-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Compiler.Optimization.Execution
import Vive.Compiler.Optimization.Borrows

/-! Read the proposed workers, their parameters and the graph. Check the
remaining uses, erased operands and feasible continuations at each call. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility FrameOccupancy Correspondence
open Analysis.Reachable

abbrev Failure := Certification.Failure

private def checkExpansion (views : Sites) (pc : Nat) (plan : Expansion graph proc (views pc) i)
    (exit : Bool → Bool) (workers : List Worker) (mask : Hidden) (positions : Positions) (j : Instr) :
    Option (PLift (Rule exit graph proc workers mask positions views pc i j)) := do
  let facts := views pc
  if ready : Composition.Ready facts.records facts.shape.get plan.action then
    let step ← checkPlaces mask positions facts (.step plan.action plan.yes plan.no) j
    if safe : Omission.Safe plan.omitted facts (positions plan.yes) ∧
        Omission.Safe plan.omitted facts (positions plan.no) then
      return ⟨.expanded plan safe ready step.down⟩
  none

private def checkRule (graph : Checked) (proc : CheckedProc) (hints : ExitHints) (read : hints = Optimizer.silentReturns graph)
    (exit : Bool → Bool) (workers : List Worker) (mask : Hidden) (positions : Positions) (views : Sites) (pc : Nat) (i j : Instr) :
    Option (PLift (Rule exit graph proc workers mask positions views pc i j)) :=
  let facts := views pc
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
          have selected := Rule.call (exit := exit) (proc := proc) (views := views) (pc := pc) w src dst valid.down
          have named := List.find?_some found
          simp only [beq_iff_eq] at named
          obtain ⟨left,rfl,rfl⟩ := h
          simpa only [left,named,Arm.ins,src,dst] using selected⟩
      none
  | .step (.call name [] args []) y n,j => do
    let summary ← InlineAccess.expand? graph name args facts.shape.get.size
    checkExpansion views pc (.inlined (y := y) (n := n) summary) exit workers mask positions j
  | .step (.cmp fn x z) y n,.step (.select op d a b t f) yes no => do
    let j : Instr := .step (.select op d a b t f) yes no
    let sel ← LiteralBranches.assignments? proc y n
    checkExpansion views pc (.literals (fn := fn) (a := x) (b := z) sel) exit workers mask positions j
  | .step (.select cmp d x y a b) next alt,j => do
    let i : Instr := .step (.select cmp d x y a b) next alt
    if j matches .step (.cmp ..) .. | .jump _ then
      if let some plan := Expansion.predicate? graph proc facts cmp d x y a b next alt then
        if let some h := checkExpansion views pc plan exit workers mask positions j then return h
    (checkPlaces mask positions facts i j).map fun step => ⟨.local_ step.down⟩
  | .step (.cmp fn x z) y n,.jump dst => do
    if let some h := checkPlaces mask positions facts (.step (.cmp fn x z) y n) (.jump dst) then
      return ⟨.local_ h.down⟩
    if let some path := Convergence.check proc views mask (positions dst) pc x z y n dst then
      return ⟨.converged path.down⟩
    let step ← Intervals.check mask positions facts fn x z y n dst
    return ⟨.local_ step.down⟩
  | i,j => (checkPlaces mask positions facts i j).map fun step => ⟨.local_ step.down⟩

private def erased : Instr → Instr → Option Nat
  | .step (.set d _) ..,.jump _ | .step (.bin _ d ..) ..,.jump _ | .step (.select _ d ..) ..,.jump _
  | .step (.select _ d ..) ..,.step (.cmp ..) ..
  | .step (.countZeros _ d _) ..,.jump _ | .step (.borrow d ..) ..,.jump _ | .step (.load d ..) ..,.jump _
  | .step (.scalar d (.project ..)) ..,.jump _ | .step (.scalar d (.copy _)) ..,.jump _ => some d
  | _,_ => none

/-- Propose different positions after each write. Each call, return and
ordinary instruction checks its own consequences in the proposed table. -/
@[noinline] def differences (a b : CheckedProc) (views : Sites) (update : Hidden → Op → Hidden := updated) : Option (Array (Option Hidden)) := Id.run do
  let omitted := b.code.mapIdx fun pc target => (a.code[pc]?).elim [] fun source =>
    match erased source target with
    | some d => [d]
    | none => Convergence.changed a views pc source target
  if omitted.all List.isEmpty then return none
  let join := fun (s t : Hidden) => s ++ t.filter (!s.contains ·)
  let table := Analysis.forward b.code.size [] join fun pc m =>
    let i := b.code[pc]!
    let after := match i with
      | .step op .. => update m op
      | _ => m
    let after := omitted[pc]!.foldl (fun held d => held.insert d) after
    match i with
    | .step (.divmod q r ..) y n => [(y,Hidden.reveal (Hidden.reveal m q) r),(n,m)]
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
  let issue := Certification.Failure.mk w.source none
  match left : p.findProc? w.source, right : q.findProc? w.name with
  | some a, some b =>
    if headers : Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf then
      let info := information source.program p a cache.frames cache.kept w.seed source.mode
      let views := info.site p.records a.decl
      let masks := differences a b views
      let positions := Flow.row masks
      if leaf : a.decl.nativeLeaf.isSome then
        return ⟨a,b,left,right,⟨positions,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges cache.hints p a b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let all ← Certification.all (xs := pcs) (P := Valid source p workers w.seed positions a b) fun pc => do
          let bad := Certification.Failure.mk w.source (some pc)
          match l : a.code[pc]?, r : b.code[pc]? with
          | some i, some j =>
            have exit : cache.hints = Optimizer.silentReturns p := by rw [calculated]; rfl
            let some pair := checkRule p a cache.hints exit (publishes cache.hints a (positions pc))
                workers (positions pc) positions views pc i j
              | if absent : ¬Flow.mayVisit info.values.get pc then
                  have never : ¬Possible source p a w.seed pc := by
                    dsimp only [info] at absent
                    rw [calculated] at absent
                    exact absent
                  return ⟨fun possible => (never possible).elim⟩
                else throw (bad "unproved operand, instruction or successor after optimization")
            have expected : views = sites source p a w.seed := by rw [show views = info.site p.records a.decl from rfl]; dsimp only [info]; rw [calculated]; rfl
            return ⟨fun _ => ⟨i,j,l,r,by simpa only [exit,expected] using pair.down⟩⟩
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
    let all ← Certification.all (checkBody p q workers source cache rfl) workers
    return ⟨workers,ok.1,ok.2,all.down⟩
  throw ⟨root,none,"a local entry must appear in both graphs"⟩

end Vive.Compiler.Optimization
