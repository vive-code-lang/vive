-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Prelude

namespace Vive.Core.Reference.Interleaving.Entry
open Scheduler (Activation World Task)

/-- A path from the named entry to its first fork, through direct calls
    if needed. A fallible conversion can also refuse before dispatch. -/
inductive Route (p : Checked) : Bool → CheckedProc → Nat → Shapes → Prop where
  | gate (c : Interleaving.Certificate p q pc) (arity : a.size = q.decl.slots.length)
      (left : Captures c.left a) (right : Captures c.right a) : Route p root q pc a
  | jump (atPC : q.code[pc]? = some (.jump i)) (next : Route p root q i a) : Route p root q pc a
  | op (atPC : q.code[pc]? = some (.step f y n)) (setup : Setup a f b refuses)
      (failure : refuses = true → root = true ∧ q.code[n]? = some (.ret false))
      (next : Route p root q y b) : Route p root q pc a
  | call (atPC : q.code[pc]? = some (.step (.call name ts xs []) y n)) (found : Machine.findProc p name = .ok callee)
      (plain : callee.decl.nativeLeaf.isSome = false) (cut : Capabilities.callCut q pc callee.decl = plainCut)
      (vacant : callee.decl.locals.all (·.byteSource.isNone) = true)
      (next : Route p false callee 0 (locals callee (select a xs))) : Route p root q pc a

private theorem hit {q : CheckedProc} {pc : Nat} {ins : Instr} (site : q.code[pc]? = some ins) : q.code[pc]! = ins := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site,Option.getD_some]

private theorem Setup.runs {a : Activation} (rule : Setup row op next refuses)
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

private theorem Route.reaches (r : Route p root q pc a) (fit : Fit a slots)
    (base : root = true → stack = []) :
    Before p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w := by
  induction r generalizing slots stack banks saved w with
  | gate c arity left right =>
    have ready := fit.inputs (m := w.memory) left right
    refine .gate c ready (fit.size.symm.trans arity) ?_
    intro tick ticks
    apply prefixes
    · exact ready
    · rfl
  | jump site _ ih =>
    apply Before.go (v := w) _ rfl (ih (banks := banks) (saved := saved) fit base)
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
  | op site rule failed _ ih =>
    rcases rule.sound (policy := policy) (m := w.memory) fit with ⟨s,ok,typed⟩ | ⟨can,bad⟩
    · exact .go (rule.runs site ok) rfl (ih typed base)
    · obtain ⟨top,ret⟩ := failed can
      cases base top
      refine .go (rule.runs site bad) rfl (.declined (slots := slots) (banks := banks) ?_)
      simp [Scheduler.active,Scheduler.advanceFrame,hit ret,Machine.advance,ret,bind,Except.bind,pure,Except.pure]
  | @call pc _ callee q row xs _ _ _ _ site found plain cut vacant _ ih =>
    have pass : Scheduler.partition plainCut noGrants = .ok (noGrants,noGrants) := rfl
    have entered : ∃ bs ks ss v, Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w =
        .ok (.active ⟨Machine.frame callee ((xs.map fun i => slots[i]!).toArray),ks,noGrants,bs,ss⟩,v) ∧
        v.memory = w.memory := by
      simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prepare_empty,found,plain,
        Machine.frame,cut,pass,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
      exact ⟨_,_,_,_,rfl,rfl⟩
    obtain ⟨_,_,_,_,ran,unchanged⟩ := entered
    exact .go ran unchanged (ih ((fit.gather _).enter vacant) (by simp))

private def route (p : Checked) (steps : Nat) (root : Bool) (q : CheckedProc) (pc : Nat) (row : Shapes) :
    Except Failure (PLift (Route p root q pc row)) := do
  let error := FrameOccupancy.Composition.Failure.mk q.decl.name (some pc)
  match steps with
  | 0 => throw (error "cycle before first dispatch")
  | rest+1 =>
    match site : q.code[pc]? with
    | some (.step .joinStart ..) =>
      let c ← Interleaving.certify p q pc
      if shape : row.size = q.decl.slots.length ∧ Captures c.left row ∧ Captures c.right row then
        return ⟨.gate c shape.1 shape.2.1 shape.2.2⟩
      throw (error "dispatch has an unproved input shape")
    | some (.jump dest) => return ⟨.jump site (← route p rest root q dest row).down⟩
    | some (.step (.call name _ xs []) ..) =>
      match found : Machine.findProc p name with
      | .error why => throw (error why)
      | .ok callee =>
        if valid : callee.decl.nativeLeaf.isSome = false ∧ Capabilities.callCut q pc callee.decl = plainCut ∧
            callee.decl.locals.all (·.byteSource.isNone) = true then
          let next ← route p rest false callee 0 (locals callee (select row xs))
          return ⟨.call site found valid.1 valid.2.1 valid.2.2 next.down⟩
        throw (error "entry calls a foreign, granted or initialized frame before dispatch")
    | some (.step op y n) =>
      let some rule := setup? row op | throw (error "unsupported preparation before dispatch")
      let next ← route p rest root q y rule.val.1
      if total : rule.val.2 = false then
        return ⟨.op site rule.property (by simp [total]) next.down⟩
      if top : root then
        match stop : q.code[n]? with
        | some (.ret false) => return ⟨.op site rule.property (fun _ => ⟨top,stop⟩) next.down⟩
        | _ => throw (error "preflight has a separate refusal path")
      throw (error "callee can refuse before dispatch")
    | _ => throw (error "setup ends before dispatch")

structure Certificate (p : Checked) (entry : String) where
  proc : CheckedProc
  found : Machine.findProc p entry = .ok proc
  args : Shapes
  shape : signature p proc.decl = some args
  vacant : proc.decl.locals.all (·.byteSource.isNone) = true
  free : proc.decl.capabilities.entry.used = false
  path : Route p true proc 0 (locals proc args)

/-- Count the available instructions because a straight-line path can
    visit a site only once before entering a cycle. -/
def certify (p : Checked) (name : String) : Except Failure (Certificate p name) := do
  let error := FrameOccupancy.Composition.Failure.mk name none
  match found : Machine.findProc p name with
  | .error why => throw (error why)
  | .ok q =>
    if q.decl.nativeLeaf.isSome || q.decl.isMethod then throw (error "no concrete caller body")
    if free : q.decl.capabilities.entry.used = false then
      if vacant : q.decl.locals.all (·.byteSource.isNone) then
        match shape : signature p q.decl with
        | none => throw (error "caller input outside the scalar and product setup proof")
        | some args =>
          let steps := (p.procs.map (·.code.size)).sum
          let path ← route p steps true q 0 (locals q args)
          return ⟨q,found,args,shape,vacant,free,path.down⟩
      throw (error "initialized byte local before dispatch")
    throw (error "caller starts with protocol grants")

private theorem ungranted (g : IR.Grants) (free : g.used = false) :
    (Runtime.Service.Grants.ofEntry g.model).initial 17 = noGrants := by
  obtain ⟨⟨tx,rx⟩,pub,txn⟩ := g
  cases tx <;> cases rx <;> cases pub <;> cases txn <;> first | rfl | contradiction

/-- The actual named entry either refuses first or reaches an interleaving
    certificate with all its input assumptions established. The caller may
    construct new products and borrow them twice before entering a helper. -/
theorem reaches (c : Certificate p name) (args : Arguments p c.proc.decl slots) :
    Before p cfg policy
      {frame := Machine.frame c.proc slots, held := (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model).initial 17,banks}
      w := by
  obtain ⟨_,e,fit⟩ := args
  cases Option.some.inj (e.symm.trans c.shape)
  rw [ungranted _ c.free]
  exact c.path.reaches (fit.enter c.vacant) (fun _ => rfl)

end Vive.Core.Reference.Interleaving.Entry
