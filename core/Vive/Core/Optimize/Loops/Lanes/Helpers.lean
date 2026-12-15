-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Core.IR.SlotCounts
import Vive.Core.Optimize.Loops.Lanes.Primitive
import Vive.Core.Optimize.EffectPlan
import Vive.ControlFlow.Joins
import Vive.IEEE.Bits

namespace Vive.Core.Loops.Lanes.Helpers

private def refuses (p : CheckedProc) (pc : Nat) := p.code[pc]? matches some (.ret false)

/-- Successors on a checked path. A checked
    primitive's refusal is handled by the original lap on replay. Both
    comparison edges remain until an actual argument selects one. -/
private def successors (p : CheckedProc) : Instr → List Nat
  | .jump next => [next]
  | .step (.cmp ..) yes no =>
    if yes == no || refuses p no then [yes] else if refuses p yes then [no] else [yes,no]
  | .step _ yes _ => [yes]
  | .ret _ | .fault => []

abbrev Joins := Thunk (Option (Nat → Nat))

/-- Project the part of the graph needed by the first unresolved branch. -/
private def joinsFrom? (p : CheckedProc) (first budget : Nat) (continues : Nat → Bool) :
    Option (Nat → Nat) :=
  ControlFlow.acyclicJoins? p.code.size first budget (fun pc =>
    if continues pc then successors p p.code[pc]! else [])

/-- A lap stops at its header and exits. -/
def lapJoins? (p : CheckedProc) (inside : Nat → Bool) (head first : Nat) :
    Option (Nat → Nat) :=
  joinsFrom? p first p.code.size (fun pc => pc != head && inside pc)

/-- Primitives safe to evaluate on both arms of a dynamic branch.
    A provisional byte store must target the same cell in both arms. -/
private def speculatable (singleStore : Bool) : Op → Bool
  | .byteStore .. => singleStore
  | .scalar _ s => !s.arithmetic && !(s matches .project ..)
  | .set .. | .bin .. | .select .. | .countZeros .. | .len .. | .move .. | .clear .. | .drop .. => true
  | .divmod _ _ _ (.lit n) => n != 0
  | _ => false

/-- Predicates accumulated in one arm only constrain lanes taking that arm. -/
private def conditionalTests (lap : Lap) (branch : Test) (tests : Array Test) (start : Nat) : Lap :=
  tests.foldl add lap (start := start)
where
  add (s : Lap) (test : Test) : Lap :=
    -- Preserve a constant upper bound so fitted maps can discharge it.
    if test.takeTrue && test.cmp == .le && (test.right matches .literal _) then
      let (next,x) := s.value (.select branch test.left test.right)
      {next with body := {next.body with tests := next.body.tests.push {test with left := x}}}
    else
      let (s,ok) := s.value (.select test (.literal 1) (.literal 0))
      let (s,accepted) := s.value (.select branch ok (.literal 1))
      {s with body := {s.body with tests := s.body.tests.push ⟨.eq,accepted,.literal 1,true⟩}}

/-- Extend the active path once at each nested branch. Descendant
    calls reuse this DAG node without walking their ancestors. -/
private def branch (s : Lap) (outer : Option Test) (inner : Test) : Lap × Test :=
  match outer with
  | none => (s, inner)
  | some active =>
    let (s,localMask) := s.value (.select inner (.literal 1) (.literal 0))
    let (s,mask) := s.value (.select active localMask (.literal 0))
    (s, ⟨.eq, mask, .literal 1, true⟩)

/-- Only the term consumes the substituted value. The helper still
    returns its original live input slots to the caller. -/
private def operand (active : Option Test) (s : Lap) (slot : Nat) (neutral : UInt64 := 0) :
    Option (Lap × Value) := do
  let x ← s.read (.reg slot)
  let some test := active | return (s, x)
  return s.value (.select test x (.literal neutral))

private def unary (op : Value → Term) (active : Option Test) (s : Lap) : Option Lap := do
  let (s,x) ← operand active s 0
  return s.term 1 (op x)

private def narrowInteger (p : IEEE.Precision) (signed : Bool)
    (active : Option Test) (s : Lap) : Option Lap := do
  let (s,x) ← operand active s 0
  let s := s.withLimits
  let s := {s with ranges := s.body.wordRanges s.limits s.ranges}
  let narrow ← x.integer32? s.ranges signed
  return s.term 1 (.fromInt32 p narrow x)

/-- Lift primitive ambient operations supported by the loop planner.
    Inactive casts accept zero. Inactive arithmetic is exact in every mode. -/
def ambientOperation? : NativeLeaf → Option (Option Test → Lap → Option Lap)
  | .ambient (.binary p op) => some fun active s => do
    let (s,x) ← operand active s 0
    let one := if active.isSome && (op matches .div) then (p.bias.toNat * p.unit).toUInt64 else 0
    let (s,y) ← operand active s 1 one
    return s.term 2 (.scalar (.binary p op x y))
  | .ambient (.fromU64 .binary64) => some (unary fun x => .scalar (.ofInt .binary64 IntDomain.word.rep x))
  | .ambient (.fromU64 .binary32) => some (narrowInteger .binary32 false)
  | .ambient (.fromI64 .binary32) => some (narrowInteger .binary32 true)
  | .ambient (.fromI32 p) => some (unary (.fromInt32 p true))
  | .ambient (.fromU32 p) => some (unary (.fromInt32 p false))
  | .ambient (.truncI32 p) => some (unary (.trunc p .i32))
  | .ambient (.truncU32 p) => some (unary (.trunc p .u32))
  | .ambient (.truncU64 p) => some (unary (.trunc p .u64))
  | .ambient (.truncI64 p) => some (unary (.trunc p .i64))
  | _ => none

private structure Context where
  effects : EffectPlan
  accepts : Ty → Bool := fun ty => ty.isScalar || ty.isByteView
  imageCount? : String → Option Nat := effects.imageCount?
  allowAmbient : Bool := false
  joinStore : Bool := false

private def Context.procedure? (c : Context) (name : String) : Option CheckedProc := do
  let p ← c.effects.procedure? name
  guard (p.decl.slots.all fun slot => c.accepts slot.ty)
  guard (c.allowAmbient || p.decl.nativeLeaf.isNone)
  return p

/-- A suspended caller keeps its names. The active arm alone owns
    the growing term graph and its cached bounds. -/
private structure Bindings where
  frame : Array (Option Value)
  views : Array (Option ViewBinding)
  cursors : Array Nat

private def save (s : Lap) : Bindings := ⟨s.frame,s.views,s.cursors⟩

private def Bindings.resume (outer : Bindings) (inner : Lap) : Lap :=
  {inner with frame := outer.frame, views := outer.views, cursors := outer.cursors}

/-- Follow jumps and comparisons decided by the captured inputs, keeping their cost
    within the lap's existing visit budget. -/
private def readEntry? (p : CheckedProc) (join : Nat) (state : Lap) : Nat → Nat → Option (Instr × Nat)
  | 0,_ => none
  | fuel+1,pc =>
    if pc == join then none else
    match p.code[pc]? with
    | some (.jump dest) => readEntry? p join state fuel dest
    | some (.step (.cmp cmp a b) yes no) => do
      let test : Test := ⟨cmp, ← state.read a, ← state.read b, true⟩
      let next := if (← test.constant?) then yes else no
      readEntry? p join state fuel next
    | some (.step (.byteLoad ..) ..) => some (p.code[pc]!,fuel)
    | _ => none

/-- Both arms read the same cell before doing any work. Share its checked
    access and keep each arm's original destination and successor. -/
private def commonRead? (state : Lap) (p : CheckedProc) (ty : Nat → Ty)
    (test : Test) (yes no join : Nat) : Option ((Lap × Nat) × (Lap × Nat)) := do
  let (.step (.byteLoad left src idx layout) a _,fuel) ← readEntry? p join state state.mapperSteps yes | none
  let (.step op@(.byteLoad right view offset kind) b _,fuel) ← readEntry? p join state fuel no | none
  guard (src == view && layout == kind && ty left == ty right)
  let i ← state.read idx
  let j ← state.read offset
  -- Constant propagation can substitute one operand of an equality
  -- on the matching edge. Use the other edge's index on both paths.
  guard (i == j || (test.cmp == .eq &&
    ((i == test.left && j == test.right) || (i == test.right && j == test.left))))
  let loaded ← state.primitive ty op
  let loaded := {loaded with mapperSteps := fuel}
  return ((((save state).resume loaded).bind left loaded.frame[right]!,a),(loaded,b))

/-- A store on both branches can publish one selected value when both
    name the same single cell. Their tests retain the source predicate. -/
private def mergedStore? (test : Test) (stores : Array Stores) (right : Lap) : Option Lap := do
  if stores.isEmpty && right.body.stores.isEmpty then return right
  let (dst,a) ← Body.singleStore? {stores}
  let (target,b) ← right.body.singleStore?
  guard (target == dst)
  let (lap,v) := right.value (.select test a b)
  return {lap with body := {lap.body with stores := Stores.add #[] dst v}}

/-- Populate the helper's formal frame and project any borrowed windows. -/
private def inputs? (caller : Lap) (p : Proc) (args : List Nat)
    (windows : List CallWindow) : Option Lap := do
  let n := p.slotCount
  let initial := {caller with frame := Array.replicate n none, views := Array.replicate n none}
  let state ← withRepeatedSlots 0 args fun repeated =>
    Analysis.Indexed.foldPairsM args p.args initial (bindArg repeated)
  windows.foldlM project state
where
  bindArg (repeated : Nat → Bool) (s : Lap) (formal actual : Nat) (slot : Slot) : Option Lap := do
    -- Sharing checks prove that each repeated scalar formal preserves its input.
    if slot.ty.isByteView then
      guard (!repeated actual)
      let view ← caller.views[actual]?.join
      return {s with views := s.views.set! formal (some view)}
    if slot.live then return s.bind formal (← caller.read (.reg actual))
    return s
  project (s : Lap) (w : CallWindow) : Option Lap := do
    let .literal count ← caller.read w.count | none
    if positive : 0 < count.toNat then
      let start ← caller.project? args[w.position]! w.start count.toNat positive
      let last := {start.val with layout := .u8, offset := start.val.offset + count.toNat - 1,
                                  tailFits := by have := start.property; simp only [ByteLayout.bytes]; omega}
      return {s with views := s.views.set! w.position (some (.slice start.val count.toNat start.property)),
                     body := {s.body with windows := s.body.windows.push last}}
    else none

private def table? (p : CheckedProc) (state : Lap) (count : Nat) : Option Lap := do
  let (slot,result) ← match p.decl.args with
    | [x,y] => do
      let input ← x.ty.intDomain?
      let result ← y.ty.intDomain?
      guard (!input.rep.signed && !result.rep.signed)
      some (1,result.rep)
    | [_] => do
      let width ← p.decl.tabulate.bind (·.width)
      some (0,{signed := false, width})
    | _ => none
  let value ← state.read (.reg 0)
  guard (value.capIn state.limits [] < count)
  return state.term slot (.imageRead (.worker p.decl.name) count result value)

private structure Worker where
  context : Context
  stack : List String
  proc : CheckedProc
  slots : Array Slot

private def Worker.ty (w : Worker) (i : Nat) := w.slots[i]!.ty

/-- Each suspended arm or caller owns its next instruction and its
    unspent forward edges. Descendants share the DAG and visit budget. -/
private inductive Visit where
  | done (s : Lap)
  | walk (w : Worker) (post : Option (Nat → Nat)) (active : Option Test)
      (pc stop : Nat) (s : Lap) (next : Lap → Option Visit) (edges : Nat := 0) (budget := s.mapperSteps)

/-- Carry the shared DAG and remaining budget across the two arms, but
    give each arm its own bindings, tests and stores until the join. -/
private def split (w : Worker) (post : Option (Nat → Nat)) (active : Option Test)
    (state : Lap) (test : Test) (yes no join : Nat) (next : Lap → Option Visit) : Visit :=
  let common := if active.isNone then commonRead? state w.proc w.ty test yes no join else none
  let ((a,yes),(b,no)) := common.getD ((state,yes),(state,no))
  let prior := a.body.tests
  let outer := if w.context.allowAmbient then active else none
  let again := second (save b) b.body.stores prior outer no
  let (first,leftPath) := branch a outer test
  .walk w post (some leftPath) yes join first again
where
  second (saved : Bindings) (pending : Array Stores) (prior : Array Test) (outer : Option Test)
      (no : Nat) (left : Lap) : Option Visit := do
    let frame := left.frame
    let tests := left.body.tests
    let stores := left.body.stores
    let fresh := {saved.resume left with body := {left.body with tests := prior, stores := pending}}
    let other := {test with takeTrue := false}
    let (second,rightPath) := branch fresh outer other
    return .walk w post (some rightPath) no join second fun right => do
      let right ← if w.context.joinStore && pending.isEmpty then mergedStore? test stores right else pure right
      let joined := {right with body := {right.body with tests := prior}}
      let joined := conditionalTests joined test tests prior.size
      let joined := conditionalTests joined other right.body.tests prior.size
      -- The second arm already supplies every unchanged or unavailable binding.
      let returning := join == w.proc.code.size
      let count := if returning then w.proc.decl.args.length else frame.size
      next <| count.fold (fun i _ s =>
        if returning && !w.proc.decl.liveOnExit true w.slots[i]! then s else
        match s.frame[i]! with
        | none => s
        | some b => match frame[i]! with
          | none => s.bind i none
          | some a => if a == b then s else s.term i (.select test a b)) joined

private def enter (context : Context) (stack : List String) (active : Option Test)
    (p : CheckedProc) (caller : Lap) (args : List Nat) (windows : List CallWindow) (first := 0)
    (next : Lap → Option Visit := some ∘ .done) : Option Visit := do
  guard (caller.mapperSteps != 0)
  guard (args.length == p.decl.args.length)
  let saved := save caller
  let mut state ← inputs? caller p.decl args windows
  let count? := p.decl.tabulate.bind fun _ => context.imageCount? p.decl.name
  if count?.isSome then state := state.withLimits
  if let some found := count?.bind (table? p state) then state := found
  else if let some leaf := p.decl.nativeLeaf then
    -- A lifted lap uses one floating environment. Reject strict arithmetic
    -- before its first ambient leaf. Primitive rejects the reverse order.
    guard (state.body.ambient || !state.body.terms.any Term.changesFPStatus)
    let apply ← ambientOperation? leaf
    state ← apply active state
    let mode := if active.isSome then FloatMode.predicated
      else if state.body.ambient then state.body.floatMode else .ambient
    state := {state with body := {state.body with floatMode := mode}}
  else
    let context := if context.allowAmbient && !(context.effects.summary p.decl.name).during.fpEnvironment
      then {context with allowAmbient := false} else context
    return .walk ⟨context,stack,p,p.decl.slots.toArray⟩ none active first p.code.size state (finish saved)
  finish saved state
where
  finish (saved : Bindings) (state : Lap) : Option Visit := do
    let result ← Analysis.Indexed.foldPairsM args p.decl.args (saved.resume state) fun result formal actual slot =>
      return if slot.ty.isScalar then
        result.bind actual (if p.decl.liveOnExit true slot then state.frame[formal]! else none)
      else result
    next result

/-- A branch rejoins the next shared instruction before interpretation
    continues. The visit budget includes both arms and every nested call. -/
private partial def run : Option Visit → Option Lap
  | none => none
  | some (.done s) => some s
  | some (.walk w post active pc stop lap next edges budget) =>
    run (go w active stop next budget post edges pc lap)
where
  -- One visit pays for an operation and a forward edge. Folded guards
  -- can leave a chain of jumps. Keep unused edges in this walk so every
  -- walk visits at most twice its allowance, even on a cycle.
  go (w : Worker) (active : Option Test) (stop : Nat) (rest : Lap → Option Visit)
      (budget : Nat) (post : Option (Nat → Nat)) (edges pc : Nat) (s : Lap) : Option Visit :=
    if pc == stop then rest s else
    let p := w.proc
    let ins := p.code[pc]!
    let useEdge := match ins with
      | .jump dst => edges != 0 && pc < dst
      | _ => false
    if !useEdge && s.mapperSteps == 0 then none else
    let state := if useEdge then s else {s with mapperSteps := s.mapperSteps - 1}
    let edges := if useEdge then edges-1 else edges+1
    let follow := go w active stop rest budget post edges
    match ins with
    | .ret true => if stop == p.code.size then rest state else none
    | .ret false | .fault => none
    | .jump next => follow next state
    | .step (.cmp cmp a b) yes no =>
      if yes == no then follow yes state else do
        let test : Test := ⟨cmp, ← state.read a, ← state.read b, true⟩
        if let some take := test.constant? then follow (if take then yes else no) state
        else if refuses p no then follow yes (← state.test test)
        else if refuses p yes then follow no (← state.test {test with takeTrue := false})
        else
          let lookup ← post <|> joinsFrom? p pc budget (fun _ => true)
          let join := lookup pc
          return split w (some lookup) active state test yes no join fun s =>
            some (.walk w (some lookup) active join stop s rest edges budget)
    | .step (.call name [] args windows) yes _ => do
      guard (!w.stack.contains name)
      let callee ← w.context.procedure? name
      enter w.context (name :: w.stack) active callee state args windows 0 fun s =>
        some (.walk w post active yes stop s rest edges budget)
    | .step op yes _ => do
      guard (active.isNone || speculatable (w.context.joinStore && state.body.stores.isEmpty) op)
      follow yes (← state.primitive w.ty op)

/-- Resume the original lap at the join. The helper evaluator admits
    only pure operations in the arms and predicates their checked guards. -/
def branchAt? (effects : EffectPlan) (p : CheckedProc) (slots : Array Slot)
    (post : Joins) (pc : Nat) (lap : Lap) (joinStore := false) : Option (Lap × Nat) := do
  let joins ← post.get
  let join := joins pc
  guard (join < p.code.size)
  let context : Context := {effects,joinStore}
  let state ← run (some (.walk ⟨context,[p.decl.name],p,slots⟩ (some joins) none pc join lap (some ∘ .done)))
  return (state, join)

/-- Expand a demanded checked call into the enclosing lap's expression DAG.
    Scalar outputs return to their own actuals and byte views keep their root. -/
def expand (effects : EffectPlan) (name : String) (caller : Lap) (args : List Nat)
    (windows : List CallWindow := []) (allowAmbient := false) : Option Lap := do
  let context : Context := {effects, allowAmbient}
  run <| enter context [name] none (← context.procedure? name) caller args windows

/-- Translate a helper's entry comparison to caller operands. The lane
    planner checks their stability before selecting a successor for the loop. -/
def expandEntry? (effects : EffectPlan) (name : String) (caller : Lap) (args : List Nat)
    (windows : List CallWindow) (take : Bool) : Option (Lap × Test) := do
  let context : Context := {effects, allowAmbient := true}
  let reader ← context.procedure? name
  let .step (.cmp cmp x y) yes no ← reader.code[0]? | none
  let actual : Arg → Option Value
    | .lit v => some (.literal v)
    | .reg i => args[i]?.bind (fun a => caller.read (.reg a))
  let test : Test := ⟨cmp, ← actual x, ← actual y, true⟩
  let state ← run <| enter context [name] none reader caller args windows (if take then yes else no)
  return (state, test)

/-- Evaluate a demanded ordinary word call with known live inputs. All results
    use the checked success frame, including vacant formals. The fixed budget
    covers calls, loop iterations and their forward edges. -/
def wordOutputs? (effects : EffectPlan) (name : String) :
    Option (Array (Option UInt64) → Option (Array (Option UInt64))) := do
  -- Constant evaluation needs literal results. Expand the definitions even
  -- when a runtime caller could load them from an immutable image.
  let context : Context := {effects, accepts := (· == .word), imageCount? := fun _ => none}
  let p ← context.procedure? name
  let actuals := List.range p.decl.args.length
  return fun inputs => do
    guard (inputs.size == actuals.length)
    let start : Lap := {
      frame := inputs.map (·.map Value.literal), views := #[], cursors := #[], mapperSteps := 256 }
    let result ← run <| enter context [name] none p start actuals []
    guard (result.body.terms.isEmpty && result.body.tests.isEmpty &&
      result.body.reads.isEmpty && result.body.stores.isEmpty)
    result.frame.mapM fun
      | none => some none
      | some (.literal n) => some (some n)
      | _ => none

end Vive.Core.Loops.Lanes.Helpers
