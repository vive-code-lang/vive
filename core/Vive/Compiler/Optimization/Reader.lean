-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Compiler.Optimization.Execution
import Vive.Compiler.Optimization.ScalarArray

/-! Read the proposed workers, their parameters and the graph. Check the
remaining uses, erased operands and feasible continuations at each call. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility FrameOccupancy Correspondence
open Analysis.Reachable

abbrev Failure := Certification.Failure

private def checkExpansion (selectedProc : CheckedProc) (views : Sites) (pc : Nat) (plan : Expansion graph proc (views pc) i)
    (exit : Bool → Bool) (workers : List Worker) (positions : Positions) (j : Instr) :
    Option (PLift (Rule exit graph proc selectedProc workers positions views pc (visible positions) i j)) := do
  let facts := views pc
  let mask := positions pc
  if ready : Composition.Ready facts.records facts.shape.get plan.action then
    let step ← checkPlaces mask positions facts (.step plan.action plan.yes plan.no) j
    if safe : ∀ dst ∈ j.successors, Omission.Safe plan.omitted facts (positions dst) then
      return ⟨.expanded plan safe ready step.down⟩
  none

private def checkRule (graph : Checked) (proc selectedProc : CheckedProc)
    (exit : Bool → Bool) (workers : List Worker) (positions : Positions) (views : Sites) (pc : Nat) (i j : Instr) :
    Option (PLift (Rule exit graph proc selectedProc workers positions views pc (visible positions) i j)) :=
  let facts := views pc
  let mask := positions pc
  let capture (c : Capture) (d y n dst : Nat) :
      Option (PLift (Rule exit graph proc selectedProc workers positions views pc (visible positions)
        (.step (c.op d) y n) (.jump dst))) := do
    if let some h := checkPlaces mask positions facts (.step (c.op d) y n) (.jump dst) then
      return ⟨.local_ h.down⟩
    if h : y = dst ∧ mask.visible c.slot ∧ Removed mask (positions y) facts d ∧ demanded selectedProc c pc then
      return ⟨by rw [←h.1]; exact .demanded c h.2.1 h.2.2.1 h.2.2.2⟩
    none
  match i, j with
  | .step (.set d (.reg src)) y n,.jump dst => capture (.word src) d y n dst
  | .step (.borrow d src path) y n,.jump dst => capture (.borrow src path) d y n dst
  | .step (.call name [] args []) y n,j => do
    let summary ← InlineAccess.expand? graph name args facts.shape.get.size
    checkExpansion selectedProc views pc (.inlined (y := y) (n := n) summary) exit workers positions j
  | .step (.cmp fn x z) y n,.step (.select op d a b t f) yes no => do
    let j : Instr := .step (.select op d a b t f) yes no
    let sel ← LiteralBranches.assignments? proc y n
    checkExpansion selectedProc views pc (.literals (fn := fn) (a := x) (b := z) sel) exit workers positions j
  | .step (.select cmp d x y a b) next alt,j => do
    let i : Instr := .step (.select cmp d x y a b) next alt
    if j matches .step (.cmp ..) .. | .jump _ then
      if let some plan := Expansion.predicate? graph proc facts cmp d x y a b next alt then
        if let some h := checkExpansion selectedProc views pc plan exit workers positions j then return h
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
  | .step op .., .jump _ => Convergence.erasedSlot? op
  | .step (.select _ d ..) .., .step (.cmp ..) .. => some d
  | _,_ => none

private def maskEdges (update : Hidden → Op → Hidden) (omitted : List Nat) (i : Instr) (m : Hidden) :
    List (Nat × Hidden) :=
  match i with
  | .step (.divmod q r ..) y n => [(y,Hidden.reveal (Hidden.reveal m q) r),(n,m)]
  | .step (.load d ..) y n | .step (.byteLoad d ..) y n => [(y,Hidden.reveal m d),(n,m)]
  | _ =>
    let after := match i with
      | .step op .. => update m op
      | _ => m
    let after := omitted.foldl (fun held d => held.insert d) after
    i.successors.map (·,after)

/-- Propose different positions after each write. Each call, return and
ordinary instruction checks its own consequences in the proposed table. -/
@[noinline] def differences (a b : CheckedProc) (views : Sites) (update : Hidden → Op → Hidden := updated) : Option (Array (Option Hidden)) := Id.run do
  let omitted := b.code.mapIdx fun pc target => (a.code[pc]?).elim [] fun source =>
    match erased source target with
    | some d => [d]
    | none => Convergence.changed a views pc source target
  if omitted.all List.isEmpty then return none
  return Flow.propose b.code.size [] Flow.joinSlots fun pc => maskEdges update omitted[pc]! b.code[pc]!

private inductive Pairing where
  | slots (positions : Positions)
  | array (table : ScalarArray.Table)

private def Pairing.positions : Pairing → Positions
  | .slots p => p
  | .array t => t.positions

private def Pairing.relation : Pairing → Relation
  | .slots p => visible p
  | .array t => t.relation

private theorem Pairing.initial (pair : Pairing) (s : Slots) : pair.relation 0 s s := by
  cases pair with
  | slots _ => rfl
  | array t => exact t.initial s

private theorem Pairing.agrees (pair : Pairing) (h : pair.relation pc s t) : Agree (pair.positions pc) s t := by
  cases pair with
  | slots _ => exact h
  | array _ => exact h.1.1

private def Pairing.resumes? (pair : Pairing) (pc : Nat) (args : List Nat) (dst : Arm) :
    Option (PLift (Resumes pair.positions pair.relation pc args dst)) :=
  match pair with
  | .slots _ => some ⟨fun _ _ _ h => h⟩
  | .array t => t.resumes? pc args dst

private def Pairing.check (pair : Pairing) (graph : Checked) (proc selectedProc : CheckedProc)
    (hints : ExitHints) (read : hints = Optimizer.silentReturns graph)
    (exit : Bool → Bool) (workers : List Worker) (views : Sites) (pc : Nat) (i j : Instr) :
    Option (PLift (Rule exit graph proc selectedProc workers pair.positions views pc pair.relation i j)) :=
  match i, j with
  | .ret x, .ret y => if h : x = y ∧ exit x then some ⟨by rw [←h.1]; exact .ret x h.2⟩ else none
  | .fault, .fault =>
    if order : proc.priorityGroupsAt pc = selectedProc.priorityGroupsAt pc then some ⟨.fault order⟩ else none
  | .step (.call name ts args ws) y n, .step (.call target other actual windows) yes no => do
    match found : workers.find? (·.name == target) with
    | none => none
    | some w =>
      if h : w.source = name ∧ other = ts ∧ actual = args ∧ proc.priorityGroupsAt pc = selectedProc.priorityGroupsAt pc then
        let src := Arm.mk ws y n
        let dst := Arm.mk windows yes no
        let valid ← invocation? graph hints read workers (pair.positions pc) pair.positions (views pc)
          w (List.mem_of_find?_eq_some found) src dst ts args
        let resume ← pair.resumes? pc args dst
        return ⟨by
          obtain ⟨left,rfl,rfl,order⟩ := h
          have selected := Rule.call (exit := exit) (views := views) w src dst valid.down resume.down order
          have named := List.find?_some found
          simp only [beq_iff_eq] at named
          simpa only [left,named,Arm.ins,src,dst] using selected⟩
      none
  | i,j => match pair with
    | .slots p => checkRule graph proc selectedProc exit workers p views pc i j
    | .array t => (ScalarArray.check t pc (views pc) i j).map fun step => ⟨.local_ step.down⟩

private def replacesArray (a b : CheckedProc) : Bool := Id.run do
  unless a.decl.locals.any (fun s => s.ty matches .array ..) do return false
  for h : pc in [:a.code.size] do
    if let .step (.object (.fill ..)) .. := a.code[pc] then
      if b.code[pc]? matches some (.jump _) | some (.step (.scalar _ (.copy _)) ..) | some (.step (.set ..) ..) then
        return true
  return false

private def arrayPairing? (a b : CheckedProc) : Option Pairing := do
  guard (replacesArray a b)
  let table ← ScalarArray.infer a b fun pos =>
    let src := a.code[pos]?.getD .fault
    let dst := b.code[pos]!
    maskEdges updated (erased src dst).toList dst
  return .array table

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
      let views := info.site p.records a
      if leaf : a.decl.nativeLeaf.isSome then
        let positions : Positions := fun _ => []
        return ⟨a,b,left,right,⟨positions,visible positions,fun _ => rfl,fun h => h,headers.1,headers.2,fun internal => by simp [internal] at leaf⟩⟩
      match found : reachableFromRoots [0] (edges cache.hints p a b) with
      | .error message => throw (issue message)
      | .ok pcs =>
        let check (pair : Pairing) : Except Failure (PLift (Covered source p q workers w)) := do
          let all ← Certification.all (xs := pcs) (P := Valid source p workers w.seed pair.positions pair.relation a b) fun pc => do
            let bad := Certification.Failure.mk w.source (some pc)
            match l : a.code[pc]?, r : b.code[pc]? with
            | some i, some j =>
              have exit : cache.hints = Optimizer.silentReturns p := by rw [calculated]; rfl
              let some rule := pair.check p a b cache.hints exit (publishes cache.hints a (pair.positions pc))
                  workers views pc i j
                | if absent : ¬Flow.mayVisit info.values.get pc then
                    have never : ¬Possible source p a w.seed pc := by
                      dsimp only [info] at absent
                      rw [calculated] at absent
                      exact absent
                    return ⟨fun possible => (never possible).elim⟩
                  else throw (bad "unproved operand, instruction or successor after optimization")
              have expected : views = sites source p a w.seed := by rw [show views = info.site p.records a from rfl]; dsimp only [info]; rw [calculated]; rfl
              return ⟨fun _ => ⟨i,j,l,r,by simpa only [exit,expected] using rule.down⟩⟩
            | _,_ => throw (bad "missing instruction in linked or optimized worker")
          return ⟨a,b,left,right,⟨pair.positions,pair.relation,pair.initial,pair.agrees,headers.1,headers.2,fun _ pc h =>
            all.down pc (((reachableFromRoots_exact found).2.1 pc).mpr (by rw [calculated]; exact h))⟩⟩
        let slots := fun () => check (.slots (Flow.row (differences a b views)))
        let some pair := arrayPairing? a b | return ← slots ()
        match check pair with
        | .ok proof => return proof
        | .error bad =>
          if let .ok proof := slots () then return proof
          throw bad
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
