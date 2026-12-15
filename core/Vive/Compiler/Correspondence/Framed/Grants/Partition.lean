-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Surface.Frame.ResidentRows
import Vive.Core.Reference.WindowSeparation

/-! Recover the parent and both saved coordinates of a loan from its
    issued operands. Sibling frames transfer input i to output i. -/
namespace Vive.Compiler.Correspondence.Framed.Grants.Partition

abbrev Cut := String × String
abbrev SourceCut := String × Option Cut
abbrev Stage := List (String × SourceCut)

private def operand (word : String) : Option SourceCut :=
  match Surface.Frame.windowParts? word with
  | none => some (word,none)
  | some (src,[a,n]) => some (src,some (a,n))
  | _ => none

private def grant (args : List String) : Option Stage := do
  let size := args.length / 2
  guard (size * 2 == args.length)
  return (args.drop size).zip (← (args.take size).mapM operand)

private def step : Command → Option Stage
  | .effect "call" (_ :: args) _ => grant args
  | .effect op [dst,src,a,n] _ =>
    if op == "view.open" || op == "bytes.window" || op == "slice.open" || op == "span.open" then
      some [(dst,src,some (a,n))] else none
  | _ => none

def stages (first : Nat) (commands : Array (Surface.Site × Command)) : Option (List Stage) :=
  let added := commands.extract first commands.size
  added.toList.reverse.mapM (fun (_,c) => step c)

/-- A subrange counts from the original base only through whole or
    prefix parents. Relaying a whole descriptor preserves its cut. -/
def origin : List Stage → String → Option SourceCut
  | [], dst => some (dst,none)
  | row :: rest, dst => match row.lookup dst with
    | none => origin rest dst
    | some (src,none) => origin rest src
    | some (src,some cut) => match origin rest src with
      | none => none
      | some (root,prior) =>
        if prior.all (·.1 == "0") then some (root,some cut) else none

abbrev FrameSlots := List (Source.Formal × String)
abbrev Windows := Nat → Source.Formal → Option Surface.Frame.Sibling.Window

def requested (direct : Bool) (window? : Windows) (x : (Source.Formal × String) × Nat) (dst : String) : SourceCut :=
  -- An unchanged call operand carries its cut into the callee’s preflight.
  let ((f,src),i) := x
  (src, if direct && dst == src then none else (window? i f).map fun w => (w.start,w.count))

abbrev Exact (slots : FrameSlots) (window? : Windows) (direct : Bool) (steps : List Stage) (issued : Array String) :=
  issued.size = slots.length ∧ ∀ x ∈ slots.zipIdx,
    origin steps issued[x.2]! = some (requested direct window? x issued[x.2]!)

def check (slots : FrameSlots) (window? : Windows) (direct : Bool) (issue : Read (Array String)) :
    Read (Array String) := fun ctx before => do
  let first := before.program.commands.size
  let (places,after) ← (issue.run ctx).run before
  let some steps := stages first after.program.commands | throw "unrecognized window grant"
  unless Exact slots window? direct steps places do throw "different issued window"
  return (places,after)

theorem checked (h : ((check slots window? direct action).run ctx).run before = .ok (places,after)) :
    ∃ steps, stages before.program.commands.size after.program.commands = some steps ∧
      Exact slots window? direct steps places := by
  obtain ⟨⟨ps,done⟩,_,last⟩ := Core.Result.bind_ok h
  dsimp only at last
  split at last
  · rename_i steps found
    split at last
    · rename_i shape
      cases last
      exact ⟨steps,found,shape⟩
    · contradiction
  · contradiction

open Surface.Frame (Callable ResidentRow ResidentFrame ResidentCall)

/-- Begin with the written callee. A child receives its store and
    index first, followed by the remaining slots in its signature. -/
def relays (callee : Callable) (plan : ResidentCall) : Option (List (List Stage)) := do
  let mut steps := []
  let groups := callee.storageRoles.filter (· matches .group _)
  let mut roles := callee.storageRoles
  for frame in plan.inner.push plan.outer do
    let actuals := if steps.isEmpty then frame.arguments else frame.arguments.drop 2
    let mut destinations := []
    for role in roles, word in actuals do
      destinations := (Surface.Frame.frameKey role, ← operand (SourceSlots.operandLabel word)) :: destinations
    let grants ← frame.grants.toList.reverse.mapM fun (_,args) => grant args
    steps := (destinations :: grants) :: steps
    roles := frame.slots.tail.map Source.Field.slot ++ groups
  return steps

/-- A group marker occupies one position for each physical member.
    Keep the marker at those positions to identify the supplying group. -/
def positions (calls : Surface.Frame.Callables) (keys values : List String) : Option (List (String × String)) := do
  let align (words : List String) : Option (List String) := words.flatMapM fun word => do
    unless Source.hasMarker word '%' do return [word]
    let (group,_) ← calls.frame? word
    return List.replicate group.fields.length word
  let keys ← align keys
  let values ← align values
  guard (keys.length == values.length)
  return keys.zip values

/-- The caller supplies the outer slots followed by the declared groups. -/
def supplied (calls : Surface.Frame.Callables) (callee : Callable) (plan : ResidentCall)
    (steps : List Stage) : String → Option String :=
  let groups := callee.storageRoles.filter (· matches .group _)
  let slots := plan.outer.slots.tail.map Source.Formal.name ++ groups.map Surface.Frame.frameKey
  let words := positions calls slots plan.state
  fun k => do
    if k.toNat?.isSome then return k
    guard (steps.all (fun stage => (stage.lookup k).all (· == (k,none))))
    (← words).lookup k

/-- Stop at the frame that binds the resident. In earlier frames the
    same parameter name can designate a collection. -/
def received (coord : String → Option String) (steps : List Stage) (key : String) : Option SourceCut := do
  let (parent,cut) ← origin steps key
  let span ← cut.mapM fun (a,n) => do return (← coord a, ← coord n)
  return (parent,span)

def projected (args : Arguments) (frame : ResidentFrame) (entry : String × List String) : Option SourceCut := do
  let slot ← frame.slots.head?
  let input ← args.inputs.find? (·.formal == entry.1)
  let cut := (input.grant?.bind Grant.extent?).map fun (a,n) => (a.saved,n.saved)
  return (".".intercalate (slot.name :: entry.2),cut)

def selector (coord : String → Option String) (frames : List ResidentFrame)
    (layers : List (List Stage)) (i : Nat) (parent? : Option Nat) : Option (String × String) := do
  let src :: index :: _ := (← frames[i-1]?).arguments | none
  let steps := ((layers.take i).drop (parent?.getD 0)).reverse.flatten
  let (owner,none) ← origin steps src | none
  let root ← if parent?.isSome then some owner else coord owner
  return (root, ← coord index)

def store (frames : List ResidentFrame) (row : ResidentRow) : Option String := do
  let some i := row.parent? | return row.store
  let slot ← (← frames[i]?).slots.head?
  return if row.store.isEmpty then slot.name else slot.name ++ "." ++ row.store

/-- The lexical roots, indices, projections and saved window words
    determine what each nested edit selects and forwards. -/
abbrev EditorExact (args : Arguments) (actuals : List String) (callee : Callable) (plan : ResidentCall) (layers : List (List Stage)) :=
  let frames := plan.outer :: plan.inner.toList.reverse
  let calls := args.buffers.calls
  let coord := supplied calls callee plan layers.flatten
  let row := positions calls (callee.storageRoles.map Surface.Frame.frameKey) actuals
  args.residents.size = frames.length ∧ row.isSome ∧
  (∀ x ∈ row.getD [], args.residents.all (fun r => (r.paths.lookup x.1).isNone) →
    (∀ layer ∈ layers, (layer.headD []).lookup x.1 = some (x.1,none)) ∧ coord x.1 = some x.2) ∧
  ∀ p ∈ (args.residents.toList.zip frames).zipIdx,
    let ((row,frame),i) := p
    (i = 0 ∨ ((store frames row).isSome ∧
      selector coord frames layers i row.parent? = (store frames row).map (·,row.index))) ∧
    ∀ x ∈ row.paths, (projected args frame x).isSome ∧
      received coord (layers.drop i).reverse.flatten x.1 = projected args frame x

def editor (args : Arguments) (actuals : List String) (callee : Callable) (plan : ResidentCall) :
    Core.Result {steps // relays callee plan = some steps ∧ EditorExact args actuals callee plan steps} := do
  match relays callee plan with
  | none => throw "unrecognized resident grant"
  | some steps =>
    if ok : EditorExact args actuals callee plan steps then return ⟨steps,rfl,ok⟩
    else throw "different resident selection or cut"

open Core.Reference
variable {view : String → ByteView} {win : Cut → Core.CallWindow} {s : Slots}

def Arrives (s : Slots) (view : String → ByteView) (win : Cut → Core.CallWindow) (row : Stage) :=
  ∀ dst src span, row.lookup dst = some (src,span) → Portion s (view src) (view dst) (span.map win)

/-- Given the saved coordinates and each successful transfer, the
    final descriptor is the exact authored cut of the original parent. -/
theorem delivered (zero : ∀ n, (win ("0",n)).start = .lit 0)
    (passed : ∀ row ∈ steps, Arrives s view win row) (h : origin steps dst = some (src,span)) :
    Portion s (view src) (view dst) (span.map win) := by
  induction steps generalizing dst src span with
  | nil => cases h; rfl
  | cons row rest ih =>
    obtain ⟨this,earlier⟩ := List.forall_mem_cons.mp passed
    unfold origin at h
    split at h
    · exact ih earlier h
    · rename_i parent slot
      rw [show view dst = view parent from this _ _ _ slot]
      exact ih earlier h
    · rename_i parent cut slot
      have taken : WindowSlice s (win cut) (view parent) (view dst) := this _ _ _ slot
      split at h
      · contradiction
      · rename_i root prior seen
        split at h
        · rename_i prefix_
          cases h
          have received := ih earlier seen
          cases prior with
          | none => rw [show view parent = view src from received] at taken; exact taken
          | some extent =>
            obtain ⟨start,n⟩ := extent
            have same : start = "0" := by simpa using prefix_
            subst start
            exact taken.enlarge (WindowSlice.prefix received (zero _))
        · contradiction

end Vive.Compiler.Correspondence.Framed.Grants.Partition
