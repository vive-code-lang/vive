-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Windows
import Vive.Core.Check.Flow.Targets

namespace Vive.Core.Reference.Interleaving.Entry
open Scheduler (Activation World Task)

/-- A path from the named entry to its first fork, through direct calls
    if needed. Conversion or window preflight can refuse before dispatch. -/
inductive Route (p : Checked) : Bool → CheckedProc → Nat → Shapes → Prop where
  | gate (c : Interleaving.Certificate p q pc) (arity : a.size = q.decl.slots.length)
      (allowed : Permitted q.decl a) (left : Captures c.left a) (right : Captures c.right a) : Route p root q pc a
  | decline (atPC : q.code[pc]? = some (.ret false)) : Route p true q pc a
  | jump (atPC : q.code[pc]? = some (.jump i)) (next : Route p root q i a) : Route p root q pc a
  | op (atPC : q.code[pc]? = some (.step f y n)) (setup : Setup a f b refuses)
      (failure : refuses = true → Route p root q n a)
      (next : Route p root q y b) : Route p root q pc a
  | call (atPC : q.code[pc]? = some (.step (.call name ts xs ws) y n)) (found : Machine.findProc p name = .ok callee)
      (plain : callee.decl.nativeLeaf.isSome = false) (cut : Capabilities.callCut q pc callee.decl = plainCut)
      (allowed : Permitted q.decl a) (prepare : Windowed q.decl a callee.decl xs ws)
      (failure : (!ws.isEmpty) = true → Route p root q n a)
      (known : initialized callee (rebase a callee.decl xs))
      (next : Route p false callee 0 (locals callee (rebase a callee.decl xs))) : Route p root q pc a

theorem Setup.runs {a : Activation} (rule : Setup row op next refuses)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (run : runOp policy a.frame.slots w.memory op = .ok ⟨ok,s,w.memory⟩) :
    Scheduler.active p cfg policy a w =
      .ok (.active {a with frame := {a.frame with pc := if ok then y else n, slots := s}},w) := by
  cases rule <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,run,bind,Except.bind,pure,Except.pure]

/-- Before the first fork, worker selection has no effect. Every step
    below is an active scheduler step and preserves the original memory. -/
inductive Before (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) : Activation → World → Prop
  | gate (c : Interleaving.Certificate p a.frame.proc a.frame.pc) (ready : Inputs c a.frame.slots w.memory)
      (length : a.frame.slots.size = a.frame.proc.decl.slots.length)
      (safe : ∀ tick ticks, ∃ next n, (Scheduler.step p cfg policy tick w (.active a) >>= fun (child,m) =>
        untilJoin p cfg policy child m ticks) = .ok (next,n) ∧ Status policy a c next ∧
        Inputs c a.frame.slots n.memory ∧ Confined (permitted c a.frame.slots) w.memory n.memory) :
      Before p cfg policy a w
  | declined (run : Scheduler.active p cfg policy a w = .ok (.returned (.returned false slots) noGrants banks,w)) :
      Before p cfg policy a w
  | go (run : Scheduler.active p cfg policy a w = .ok (.active b,v)) (same : v.memory = w.memory)
      (rest : Before p cfg policy b v) : Before p cfg policy a w

private theorem Route.reaches (r : Route p root q pc a) (fit : Fit o a slots) (safe : o.valid w.memory)
    (base : root = true → stack = []) :
    Before p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w := by
  induction r generalizing slots stack banks saved w o with
  | gate c arity allowed left right =>
    have ready := fit.inputs safe allowed left right
    refine .gate c ready (fit.size.symm.trans arity) ?_
    intro tick ticks
    apply prefixes
    · exact ready
    · rfl
  | decline site =>
    cases base rfl
    refine .declined (slots := slots) (banks := banks) ?_
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
  | jump site _ ih =>
    apply Before.go (v := w) _ rfl (ih (banks := banks) (saved := saved) fit safe base)
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
  | op site rule _ _ no ih =>
    rcases rule.sound (policy := policy) (m := w.memory) fit with ⟨s,ok,typed⟩ | ⟨can,bad⟩
    · exact .go (rule.runs site ok) rfl (ih typed safe base)
    · exact .go (rule.runs site bad) rfl (no can fit safe base)
  | call site found plain cut allowed prepare _ known _ no ih =>
    rcases prepare.prepare fit (fit.valid safe allowed) with refused|⟨args,parents,take,shape,rights⟩
    · exact .go (rejectedCall site refused) rfl (no (refusedWindow refused) fit safe base)
    · obtain ⟨_,_,ran,unchanged⟩ := enterCall (cfg := cfg) (policy := policy) (w := w)
        (stack := stack) (banks := banks) (saved := saved) site take found plain cut
      exact .go ran unchanged (ih (shape.enter known) (unchanged.symm ▸ rights) (by simp))

private structure Arrival where
  pc : Nat
  row : Shapes
  deriving DecidableEq

private instance : Hashable Arrival := ⟨fun st => hash st.pc⟩

private abbrev Search (p : Checked) (root : Bool) (q : CheckedProc) :=
  StateT (Std.DHashMap Arrival fun st => PLift (Route p root q st.pc st.row)) (Except Failure)

/-- Compare incoming shapes only at merges. Once proved, a common
    continuation need not be traversed again for every branch choice. -/
private def route (p : Checked) (steps : Nat) (root : Bool) (q : CheckedProc) (uses : Array Nat)
    (pc : Nat) (row : Shapes) : Search p root q (PLift (Route p root q pc row)) := do
  let key := Arrival.mk pc row
  let share := uses[pc]! > 1
  if share then
    if let some ready := (← get).get? key then return ready
  let visit : Search p root q (PLift (Route p root q pc row)) := do
    let error := Certification.Failure.mk q.decl.name (some pc)
    match steps with
    | 0 => throw (error "cycle before first dispatch")
    | rest+1 =>
      let failure (n : Nat) (may : Bool) : Search p root q (PLift (may = true → Route p root q n row)) := do
        if h : may then
          let next ← route p rest root q uses n row
          return ⟨fun _ => next.down⟩
        else return ⟨fun ok => False.elim (h ok)⟩
      match site : q.code[pc]? with
      | some (.step .joinStart ..) =>
        let c ← Interleaving.certify p q pc
        if shape : row.size = q.decl.slots.length ∧ Permitted q.decl row ∧ Captures c.left row ∧ Captures c.right row then
          return ⟨.gate c shape.1 shape.2.1 shape.2.2.1 shape.2.2.2⟩
        throw (error "dispatch has an unproved input shape")
      | some (.ret false) =>
        if top : root then return ⟨top.symm ▸ .decline site⟩
        throw (error "helper refuses before dispatch")
      | some (.jump dest) => return ⟨.jump site (← route p rest root q uses dest row).down⟩
      | some (.step (.call name _ xs ws) _ n) =>
        match found : Machine.findProc p name with
        | .error why => throw (error why)
        | .ok callee =>
          let child := rebase row callee.decl xs
          if valid : callee.decl.nativeLeaf.isSome = false ∧ Capabilities.callCut q pc callee.decl = plainCut ∧
              initialized callee child = true then
            if loans : Permitted q.decl row ∧ Windowed q.decl row callee.decl xs ws then
              let rejected ← failure n (!ws.isEmpty)
              let next ← (route p rest false callee (Check.Flow.predecessors callee.code) 0 (locals callee child)).run' {}
              return ⟨.call site found valid.1 valid.2.1 loans.1 loans.2 rejected.down valid.2.2 next.down⟩
            throw (error "window arguments lack a backed, exclusive origin")
          throw (error "entry calls a foreign, granted or initialized frame before dispatch")
      | some (.step op y n) =>
        let some rule := setup? row op | throw (error "unsupported preparation before dispatch")
        let rejected ← failure n rule.val.2
        let next ← route p rest root q uses y rule.val.1
        return ⟨.op site rule.property rejected.down next.down⟩
      | _ => throw (error "setup ends before dispatch")
  let ready ← visit
  if share then modify (·.insert key ready)
  return ready

structure Certificate (p : Checked) (entry : String) where
  proc : CheckedProc
  found : Machine.findProc p entry = .ok proc
  args : Shapes
  shape : signature p proc.decl = some args
  known : initialized proc args = true
  free : proc.decl.capabilities.entry.used = false
  path : Route p true proc 0 (locals proc args)

/-- An acyclic route through direct calls visits at most all the
    instructions of the graph before refusal or first dispatch. -/
def certify (p : Checked) (name : String) : Except Failure (Certificate p name) := do
  let error := Certification.Failure.mk name none
  match found : Machine.findProc p name with
  | .error why => throw (error why)
  | .ok q =>
    if q.decl.nativeLeaf.isSome || q.decl.isMethod then throw (error "no concrete caller body")
    if free : q.decl.capabilities.entry.used = false then
      match shape : signature p q.decl with
      | none => throw (error "caller input type outside the dispatch setup proof")
      | some args =>
        if known : initialized q args then
          let steps := (p.procs.map (·.code.size)).sum
          let path ← (route p steps true q (Check.Flow.predecessors q.code) 0 (locals q args)).run' {}
          return ⟨q,found,args,shape,known,free,path.down⟩
        throw (error "unsupported byte local before dispatch")
    throw (error "caller starts with protocol grants")

theorem ungranted (g : IR.Grants) (free : g.used = false) :
    (Runtime.Service.Grants.ofEntry g.model).initial 17 = noGrants := by
  obtain ⟨⟨tx,rx⟩,pub,txn⟩ := g
  cases tx <;> cases rx <;> cases pub <;> cases txn <;> first | rfl | contradiction

/-- The actual named entry either refuses first or reaches an interleaving
    certificate with all its input assumptions established. The caller may
    construct new products and borrow them twice before entering a helper. -/
theorem reaches (c : Certificate p name) (args : Arguments p c.proc.decl slots w.memory) :
    Before p cfg policy
      {frame := Machine.frame c.proc slots, held := (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model).initial 17,banks}
      w := by
  obtain ⟨_,e,fit,safe⟩ := args
  cases Option.some.inj (e.symm.trans c.shape)
  rw [ungranted _ c.free]
  exact c.path.reaches (fit.enter c.known) safe (fun _ => rfl)

end Vive.Core.Reference.Interleaving.Entry
