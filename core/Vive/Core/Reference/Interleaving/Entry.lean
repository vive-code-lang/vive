-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Windows
import Vive.Core.Check.Flow.Targets

namespace Vive.Core.Reference.Interleaving.Entry
open Scheduler (Activation World Task)

/-- Follow setup, helper returns and refusals up to the first fork.
    The frame count gives each set of projected inputs a distinct origin. -/
inductive Route (p : Checked) : (Nat → Bool → Shapes → Prop) → CheckedProc → Nat → Nat → Shapes → Prop where
  | gate (c : Interleaving.Certificate p q pc) (arity : a.size = q.decl.slots.length)
      (allowed : Permitted q.decl a (c.site.left.slots ++ c.site.right.slots))
      (left : Captures c.left a) (right : Captures c.right a) : Route p done q frame pc a
  | finish (atPC : q.code[pc]? = some (.ret ok)) (ready : done frame ok a) : Route p done q frame pc a
  | jump (atPC : q.code[pc]? = some (.jump i)) (next : Route p done q frame i a) : Route p done q frame pc a
  | op (atPC : q.code[pc]? = some (.step f y n)) (setup : Setup a f b refuses)
      (failure : refuses = true → Route p done q frame n a)
      (next : Route p done q frame y b) : Route p done q frame pc a
  | call (atPC : q.code[pc]? = some (.step (.call name ts xs ws) y n)) (found : Machine.findProc p name = .ok callee)
      (plain : callee.decl.nativeLeaf.isSome = false) (cut : Capabilities.callCut q pc callee.decl = plainCut)
      (projected : ws.isEmpty = false → Permitted q.decl a xs ∧ Windowed q.decl a callee.decl xs ws)
      (failure : (!ws.isEmpty) = true → Route p done q frame n a)
      (known : initialized callee (callShapes frame a callee.decl xs ws))
      (child : Route p returned callee (nextFrame frame ws) 0 (locals callee (callShapes frame a callee.decl xs ws)))
      (resume : ∀ fresh ok b, returned fresh ok b → Route p done q fresh (if ok then y else n) (resumed a xs ws b)) :
      Route p done q frame pc a

theorem Setup.runs {a : Activation} (rule : Setup row op next refuses)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (run : runOp policy a.frame.slots w.memory op = .ok ⟨ok,s,w.memory⟩) :
    ∃ banks, Scheduler.active p cfg policy a w =
      .ok (.active {a with frame := {a.frame with pc := if ok then y else n, slots := s},banks},w) := by
  cases rule
  case' data action => cases action
  all_goals simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,run,bind,Except.bind,pure,Except.pure]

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

private theorem Before.advance
    (run : ∃ banks, Scheduler.active p cfg policy a w = .ok (.active ⟨f,ks,noGrants,banks,saved⟩,w))
    (next : ∀ banks, Before p cfg policy ⟨f,ks,noGrants,banks,saved⟩ w) : Before p cfg policy a w := by
  obtain ⟨bs,step⟩ := run
  exact .go step rfl (next bs)

private theorem Route.reaches (r : Route p done q frame pc a) (size : frame = o.length)
    (fit : Fit o a slots) (safe : Frames.valid o w.memory)
    (base : ∀ {last ok row out bs v fresh}, o <+: fresh → q.code[last]? = some (.ret ok) → done fresh.length ok row →
      Fit fresh row out → Frames.valid fresh v.memory → Before p cfg policy ⟨⟨q,last,out⟩,stack,noGrants,bs,saved⟩ v) :
    Before p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w := by
  induction r generalizing slots stack banks saved w o with
  | gate c arity allowed left right =>
    have ready := fit.inputs safe allowed left right
    refine .gate c ready (fit.size.symm.trans arity) ?_
    intro tick ticks
    apply prefixes
    · exact ready
    · rfl
  | finish site ok => exact base List.prefix_rfl site (size ▸ ok) fit safe
  | jump site _ ih =>
    apply Before.go (v := w) _ rfl (ih (banks := banks) (saved := saved) size fit safe base)
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
  | op site rule _ _ no ih =>
    rcases rule.sound (policy := policy) (m := w.memory) fit with ⟨s,ok,typed⟩ | ⟨can,bad⟩
    · exact Before.advance (rule.runs site ok) fun _ => ih size typed safe base
    · exact Before.advance (rule.runs site bad) fun _ => no can size fit safe base
  | call site found plain cut projected _ known _ _ no enter resume =>
    cases size
    rcases callSetup fit safe projected with refused|⟨args,parents,take,shape,rights⟩
    · exact .go (rejectedCall site refused) rfl (no (refusedWindow refused) rfl fit safe base)
    obtain ⟨_,_,ran,unchanged⟩ := enterCall (cfg := cfg) (policy := policy) (w := w)
      (stack := stack) (banks := banks) (saved := saved) site take found plain cut
    refine .go ran unchanged (enter issued_length.symm (shape.enter known) (unchanged.symm ▸ rights) ?_)
    intro last ok row out bs v fresh more stop returned typed valid
    have extended := issued_grows.trans more
    have published := (fit.grow extended).resume typed take
    exact Before.advance (ordinaryReturn stop parents) fun _ =>
      resume _ ok row returned rfl published valid (fun next => base (extended.trans next))

private structure Arrival where
  frame : Nat
  pc : Nat
  row : Shapes
  deriving DecidableEq

private instance : Hashable Arrival := ⟨fun st => hash st.pc⟩

private abbrev Search σ := ExceptT Failure (ST σ)
private abbrev Target := Nat → Bool → Shapes → Prop

private structure Scope (σ : Type) (p : Checked) (q : CheckedProc) (done : Target) where
  check : Nat → (frame : Nat) → (ok : Bool) → (a : Shapes) → Search σ (PLift (done frame ok a))
  uses : Array Nat
  seen : ST.Ref σ (Std.DHashMap Arrival fun st => PLift (Route p done q st.frame st.pc st.row))

private def Scope.open (p : Checked) (q : CheckedProc) (done : Target)
    (check : Nat → (frame : Nat) → (ok : Bool) → (a : Shapes) → Search σ (PLift (done frame ok a))) :
    Search σ (Scope σ p q done) := do
  return ⟨check,Check.Flow.predecessors q.code,← ST.mkRef {}⟩

/-- Keep one setup path in the emitted reader for all primitive opcodes. -/
private inductive Action (op : Op) where
  | fork
  | call (name : String) (ts : List Ty) (xs : List Nat) (ws : List CallWindow) (site : op = .call name ts xs ws)
  | setup

private def action : (op : Op) → Action op
  | .joinStart => .fork
  | .call name ts xs ws => .call name ts xs ws rfl
  | _ => .setup

/-- Compare incoming shapes only at merges. Once proved, a common
    continuation need not be traversed again for every branch choice. -/
private def route (steps : Nat) (exit : Scope σ p q done)
    (frame pc : Nat) (row : Shapes) : Search σ (PLift (Route p done q frame pc row)) := do
  let key := Arrival.mk frame pc row
  let share := exit.uses[pc]! > 1
  if share then
    if let some ready := (← exit.seen.get).get? key then return ready
  let visit : Search σ (PLift (Route p done q frame pc row)) := do
    let error := Certification.Failure.mk q.decl.name (some pc)
    match steps with
    | 0 => throw (error "cycle before first dispatch")
    | rest+1 =>
      let failure (n : Nat) (may : Bool) : Search σ (PLift (may = true → Route p done q frame n row)) := do
        if h : may then
          let next ← route rest exit frame n row
          return ⟨fun _ => next.down⟩
        else return ⟨fun ok => False.elim (h ok)⟩
      match site : q.code[pc]? with
      | some (.ret ok) => return ⟨.finish site (← exit.check pc frame ok row).down⟩
      | some (.jump dest) => return ⟨.jump site (← route rest exit frame dest row).down⟩
      | some (.step op y n) =>
        match action op with
        | .fork =>
          let c ← Interleaving.certify p q pc
          if shape : row.size = q.decl.slots.length ∧ Permitted q.decl row (c.site.left.slots ++ c.site.right.slots) ∧
              Captures c.left row ∧ Captures c.right row then
            return ⟨.gate c shape.1 shape.2.1 shape.2.2.1 shape.2.2.2⟩
          throw (error "dispatch has an unproved input shape")
        | .call name ts xs ws kind =>
          have site : q.code[pc]? = some (.step (.call name ts xs ws) y n) := kind ▸ site
          match found : Machine.findProc p name with
          | .error why => throw (error why)
          | .ok callee =>
            let child := callShapes frame row callee.decl xs ws
            if valid : callee.decl.nativeLeaf.isSome = false ∧ Capabilities.callCut q pc callee.decl = plainCut ∧
                initialized callee child = true then
              if loans : ws.isEmpty = false → Permitted q.decl row xs ∧ Windowed q.decl row callee.decl xs ws then
                let rejected ← failure n (!ws.isEmpty)
                let returned ← Scope.open p callee
                  (fun fresh ok out => Route p done q fresh (if ok then y else n) (resumed row xs ws out))
                  (fun _ fresh ok out => route rest exit fresh (if ok then y else n) (resumed row xs ws out))
                let next ← route rest returned (nextFrame frame ws) 0 (locals callee child)
                return ⟨.call site found valid.1 valid.2.1 loans rejected.down valid.2.2 next.down (fun _ _ _ path => path)⟩
              throw (error "window arguments lack a backed, exclusive origin")
            throw (error "entry calls a foreign, granted or initialized frame before dispatch")
        | .setup =>
          let some rule := setup? row op | throw (error "unsupported preparation before dispatch")
          let rejected ← failure n rule.val.2
          let next ← route rest exit frame y rule.val.1
          return ⟨.op site rule.property rejected.down next.down⟩
      | _ => throw (error "setup ends before dispatch")
  let ready ← visit
  if share then exit.seen.modify (·.insert key ready)
  return ready

structure Certificate (p : Checked) (entry : String) where
  proc : CheckedProc
  found : Machine.findProc p entry = .ok proc
  args : Shapes
  shape : signature p proc.decl = some args
  known : initialized proc args = true
  free : proc.decl.capabilities.entry.used = false
  path : Route p (fun _ ok _ => ok = false) proc 1 0 (locals proc args)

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
          let path ← runST fun σ => ExceptT.run do
            let finish ← Scope.open (σ := σ) p q (fun _ ok _ => ok = false) fun pos _ ok _ =>
              if early : ok = false then pure ⟨early⟩ else throw ⟨name,some pos,"entry succeeds before dispatch"⟩
            route steps finish 1 0 (locals q args)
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
  apply c.path.reaches rfl (fit.enter c.known) safe.first
  intro pc ok row out bs v fresh more site refused _ _
  cases refused
  refine .declined (slots := out) (banks := bs) ?_
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Interleaving.Entry
