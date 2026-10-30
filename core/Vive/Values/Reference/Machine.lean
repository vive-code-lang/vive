import Vive.Values.Reference.Operations

/-! Step and execute checked procedure frames, including calls, returns, and fault unwinding. -/
namespace Vive.Values

namespace Reference.Machine

structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

structure Continuation where
  caller : Frame
  args : List Nat
  parents : List (Nat × ByteView)
  yes : Nat
  no : Nat

def findProc (p : Checked) (name : String) : Result CheckedProc :=
  match p.findProc? name with
  | some proc => .ok proc
  | none => throw s!"unknown value procedure '{name}'"

def frame (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, entrySlots p args⟩

inductive Stop where
  | returned (ok : Bool) (slots : Slots)
  | fault (message : String)

private def releaseFrame (f : Frame) (mem : Memory) :=
  f.slots.foldr (fun slot m => slot.elim m (fun v => release v m)) mem

inductive Next where
  | stop (out : Stop) (mem : Memory)
  | next (frame : Frame) (stack : List Continuation) (mem : Memory)

@[noinline, simp] private def advanceOp (policy : RunPolicy) (f : Frame) (stack : List Continuation)
    (mem : Memory) (op : Op) (yes no : Nat) : Result Next := do
  let e ← runOp policy f.slots mem op
  return .next { f with pc := if e.ok then yes else no, slots := e.slots } stack e.mem

/-- One actual machine instruction. The interpreter and the history proof
    use this same successor, including return writes and fault cleanup. -/
@[inline] def advance (p : Checked) (policy : RunPolicy) (f : Frame)
    (stack : List Continuation) (mem : Memory) : Result Next := do
  let some instr := f.proc.code[f.pc]? | throw s!"reference: missing instruction at {f.pc}"
  match instr with
  | .fault =>
    let mem := stack.foldl (fun m k => releaseFrame k.caller m) (releaseFrame f mem)
    let loc := (f.proc.decl.body[f.pc]?.map (·.location)).getD f.proc.decl.location
    return .stop (.fault s!"{loc}: fault in value procedure '{f.proc.decl.name}'") mem
  | .ret ok =>
    match stack with
    | [] => return .stop (.returned ok f.slots) mem
    | k :: rest =>
      let slots := restoreArgs k.caller.slots k.args (restoreParents k.parents f.slots)
      return .next { k.caller with pc := if ok then k.yes else k.no, slots } rest mem
  | .jump pc => return .next { f with pc } stack mem
  | .step (.call name _ args windows) yes no =>
    let some (values, parents) ← prepareCall f.slots args windows | return .next { f with pc := no } stack mem
    let callee ← findProc p name
    if callee.decl.foreignSymbol.isSome then
      throw s!"reference execution does not support trusted foreign leaf '{name}'"
    let saved := moveArgs f.slots args
    let k := Continuation.mk { f with slots := saved } args parents yes no
    return .next (frame callee values) (k :: stack) mem
  | .step op yes no => advanceOp policy f stack mem op yes no


/-- At a checked take instruction the physical element count decides the next
    branch. An empty batch leaves the frame and memory untouched apart from
    the program counter. -/
theorem take_at (f : Frame) (stack : List Continuation)
    (atTake : f.proc.code[f.pc]? = some (.step (.take buf elem) yes no))
    (held : liveAt f.slots buf = .ok (.buffer cap cells)) :
    advance p policy f stack mem =
      match cells.back? with
      | some v =>
        let updated := (f.slots.set! buf (some (.buffer cap cells.pop))).set! elem (some v)
        .ok (.next {f with pc := yes, slots := updated} stack mem)
      | none => .ok (.next {f with pc := no} stack mem) := by
  cases last : cells.back? <;>
    simp [advance, atTake, take_buffer held, last, bind, Except.bind, pure, Except.pure]

/-- A real machine step on a singleton batch transfers the original item
    to the vacant destination and leaves the owning buffer empty. -/
theorem take_singleton (f : Frame) (stack : List Continuation)
    (atTake : f.proc.code[f.pc]? = some (.step (.take buf elem) yes no))
    (atBuf : f.slots[buf]? = some (some (.buffer cap #[item])))
    (atDst : f.slots[elem]? = some none) (apart : buf ≠ elem) :
    ∃ next : Frame, advance p policy f stack mem = .ok (.next next stack mem) ∧
      next.pc = yes ∧ liveAt next.slots buf = .ok (.buffer cap #[]) ∧
      liveAt next.slots elem = .ok item := by
  let slots := (f.slots.set! buf (some (.buffer cap #[]))).set! elem (some item)
  refine ⟨{f with pc := yes, slots}, ?_, rfl, ?_, ?_⟩
  · have held : liveAt f.slots buf = .ok (.buffer cap #[item]) := by simp [liveAt, atBuf]
    simpa [slots] using (take_at (p := p) (policy := policy) (mem := mem) f stack atTake held)
  · obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp atBuf
    simp [slots, liveAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne apart.symm,
      Array.getElem?_setIfInBounds_self, inside]
  · obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp atDst
    simp [slots, liveAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, inside]

def exec (p : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0, _, _, _ => throw "value execution exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    match ← advance p policy f stack mem with
    | .stop out final => return (out,final)
    | .next next rest final => exec p policy fuel next rest final

end Reference.Machine

end Vive.Values
