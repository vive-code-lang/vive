-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Core.IR.SlotCounts
import Vive.Core.Optimize.Loops.Lanes.Primitive
import Vive.Core.Optimize.Loops.Lanes.Widths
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
    Option (Nat → Nat) := do
  let mut pcs := #[first]
  let mut ids := ({} : Std.HashMap Nat Nat).insert first 0
  let mut edges := #[]
  while edges.size < pcs.size do
    guard (pcs.size ≤ budget)
    let pc := pcs[edges.size]!
    let mut next := []
    if continues pc then
      for dst in successors p p.code[pc]! do
        let (known,updated) := ids.getThenInsertIfNew? dst pcs.size
        ids := updated
        let i := known.getD pcs.size
        if known.isNone then pcs := pcs.push dst
        next := i :: next
    edges := edges.push next.reverse
  let post ← ControlFlow.acyclicJoins? edges 0
  let stop := p.code.size
  return fun pc => pcs[post[ids[pc]!]!]?.getD stop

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

private def joinFrames (lap : Lap) (yes no : Array (Option Value)) (test : Test)
    (needed : Nat → Bool) : Lap := Id.run do
  let mut s := lap
  for i in [:yes.size] do
    if !needed i then continue
    match yes[i]!, no[i]! with
    | some a, some b =>
      let (next,v) := s.value (.select test a b)
      s := next.bind i (some v)
    | _,_ => s := s.bind i none
  return s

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
  let narrow ← x.integer32? s.body.wordRanges signed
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

/-- A branch or call extends the term graph and its cached bounds together.
    Restore only the enclosing names before reconciling its outputs. -/
private def resume (outer inner : Lap) : Lap :=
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
  return (((resume state loaded).bind left loaded.frame[right]!,a),(loaded,b))

/-- A store on both branches can publish one selected value when both
    name the same single cell. Their tests retain the source predicate. -/
private def mergedStore? (test : Test) (left right : Lap) : Option Lap := do
  if left.body.stores.isEmpty && right.body.stores.isEmpty then return right
  let (dst,a) ← left.body.singleStore?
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

mutual

/-- A branch rejoins the next shared instruction before interpretation
    continues. The visit budget includes both arms and every nested call. -/
private partial def walk (w : Worker) (joins : Option (Nat → Nat)) (active : Option Test)
    (start stop : Nat) (lap : Lap) : Option Lap := do
  let p := w.proc
  let mut pc := start
  let mut state := lap
  let mut post := joins
  -- One visit pays for an operation and a forward edge. Folded guards
  -- can leave a chain of jumps. Keep unused edges in this walk so every
  -- walk visits at most twice its allowance, even on a cycle.
  let mut edges := 0
  while pc != stop do
    let ins := p.code[pc]!
    if let .jump next := ins then
      if pc < next && edges > 0 then
        edges := edges - 1
        pc := next
        continue
    edges := edges + 1
    guard (state.mapperSteps != 0)
    state := {state with mapperSteps := state.mapperSteps - 1}
    match ins with
    | .ret true => guard (stop == p.code.size); return state
    | .ret false | .fault => return ← none
    | .jump next => pc := next
    | .step (.cmp cmp a b) yes no =>
      if yes == no then pc := yes; continue
      let test : Test := ⟨cmp, ← state.read a, ← state.read b, true⟩
      if let some take := test.constant? then
        pc := if take then yes else no
      else if refuses p no then
        state ← state.test test
        pc := yes
      else if refuses p yes then
        state ← state.test {test with takeTrue := false}
        pc := no
      else
        if post.isNone then
          post := joinsFrom? p pc lap.mapperSteps (fun _ => true)
        let join := (← post) pc
        state ← split w post active state test yes no join
        pc := join
    | .step (.call name [] args windows) yes _ =>
      guard (!w.stack.contains name)
      let callee ← w.context.procedure? name
      state ← enter w.context (name :: w.stack) active callee state args windows
      pc := yes
    | .step op yes _ =>
      guard (active.isNone || speculatable (w.context.joinStore && state.body.stores.isEmpty) op)
      state ← state.primitive w.ty op
      pc := yes
  return state

/-- Carry the shared DAG and remaining budget across the two arms, but
    give each arm its own bindings, tests and stores until the join. -/
private partial def split (w : Worker) (post : Option (Nat → Nat)) (active : Option Test)
    (state : Lap) (test : Test) (yes no join : Nat) : Option Lap := do
  let common := if active.isNone then commonRead? state w.proc w.ty test yes no join else none
  let ((a,yes),(b,no)) := common.getD ((state,yes),(state,no))
  let prior := a.body.tests
  let outer := if w.context.allowAmbient then active else none
  let (first,leftPath) := branch a outer test
  let left ← walk w post (some leftPath) yes join first
  let fresh := {resume b left with body := {left.body with tests := prior, stores := b.body.stores}}
  let other := {test with takeTrue := false}
  let (second,rightPath) := branch fresh outer other
  let right ← walk w post (some rightPath) no join second
  let right ← if w.context.joinStore && b.body.stores.isEmpty then mergedStore? test left right else pure right
  let joined := {right with body := {right.body with tests := prior}}
  let joined := conditionalTests joined test left.body.tests prior.size
  let joined := conditionalTests joined other right.body.tests prior.size
  let p := w.proc
  let needed := fun i => join != p.code.size ||
    (i < p.decl.args.length && p.decl.liveOnExit true w.slots[i]!)
  return joinFrames joined left.frame right.frame test needed

private partial def enter (context : Context) (stack : List String) (active : Option Test)
    (p : CheckedProc) (caller : Lap) (args : List Nat) (windows : List CallWindow) (first : Nat := 0) : Option Lap := do
  guard (caller.mapperSteps != 0)
  guard (args.length == p.decl.args.length)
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
    state ← walk ⟨context,stack,p,p.decl.slots.toArray⟩ none active first p.code.size state
  Analysis.Indexed.foldPairsM args p.decl.args (resume caller state) fun result formal actual slot =>
    return if slot.ty.isScalar then
      result.bind actual (if p.decl.liveOnExit true slot then state.frame[formal]! else none)
    else result

end

/-- Resume the original lap at the join. The helper evaluator admits
    only pure operations in the arms and predicates their checked guards. -/
def branchAt? (effects : EffectPlan) (p : CheckedProc) (slots : Array Slot)
    (post : Joins) (pc : Nat) (lap : Lap) (joinStore := false) : Option (Lap × Nat) := do
  let joins ← post.get
  let join := joins pc
  guard (join < p.code.size)
  let context : Context := {effects,joinStore}
  let state ← walk ⟨context,[p.decl.name],p,slots⟩ (some joins) none pc join lap
  return (state, join)

/-- Expand a demanded checked call into the enclosing lap's expression DAG.
    Scalar outputs return to their own actuals and byte views keep their root. -/
def expand (effects : EffectPlan) (name : String) (caller : Lap) (args : List Nat)
    (windows : List CallWindow := []) (allowAmbient := false) : Option Lap := do
  let context : Context := {effects, allowAmbient}
  enter context [name] none (← context.procedure? name) caller args windows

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
  let state ← enter context [name] none reader caller args windows (if take then yes else no)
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
    let result ← enter context [name] none p start actuals []
    guard (result.body.terms.isEmpty && result.body.tests.isEmpty &&
      result.body.reads.isEmpty && result.body.stores.isEmpty)
    result.frame.mapM fun
      | none => some none
      | some (.literal n) => some (some n)
      | _ => none

end Vive.Core.Loops.Lanes.Helpers
