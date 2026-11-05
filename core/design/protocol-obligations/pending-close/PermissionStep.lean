import PendingClose
import Vive.Core.Check
import Vive.Core.ForeignWords
import Vive.Compiler.Load

namespace PermissionStep
open Vive.Core Vive.Core.Reference
open Vive.Core.Reference.Machine

def authorizeCode : Array Instr :=
  #[.step (.borrow 2 0 ⟨false,[]⟩) 1 1, .step (.borrow 3 2 ⟨true,[0]⟩) 2 2,
    .step (.readRef 4 3) 3 3, .step (.drop 3) 4 4, .step (.drop 2) 5 5,
    .step (.call "raw_permission" [] [4] []) 6 8, .step (.pack 1 [0]) 7 7,
    .ret true, .ret false]

/-- A kernel-checked witness for the portion of the actual checked CFG covered
    by this proof. Other instruction sequences simply yield no witness. -/
def recognize (code : Array Instr) : Option (PLift (code = authorizeCode)) :=
  match eq : code.toList with
  | [.step (.borrow 2 0 ⟨false,[]⟩) 1 1, .step (.borrow 3 2 ⟨true,[0]⟩) 2 2,
     .step (.readRef 4 3) 3 3, .step (.drop 3) 4 4, .step (.drop 2) 5 5,
     .step (.call "raw_permission" [] [4] []) 6 8, .step (.pack 1 [0]) 7 7,
     .ret true, .ret false] =>
      some ⟨by cases code with | mk data => simp [authorizeCode] at eq ⊢; exact eq⟩
  | _ => none

def held (id answer : UInt64) : Value := .record [.word id, .word answer]
def start (proc : CheckedProc) (id answer : UInt64) : Frame :=
  ⟨proc, 0, #[some (held id answer), none, none, none, none]⟩

/-- The ordinary reference machine has no foreign provider. At this one
    granted word leaf, use the same call-frame projection as the native ABI
    and expose the actual input sent to the provider. Other instructions run
    through the existing machine step. -/
def step (p : Checked) (raw : Proc) (status : Bool) (reported : Nat → UInt64) (f : Frame) (mem : Memory) :
    Result (Option Value × Next) := do
  match f.proc.code[f.pc]? with
  | some (.step (.call "raw_permission" [] [i] []) yes no) =>
    let some (values, parents) ← prepareCall f.slots [i] [] |
      return (none, .next { f with pc := no } [] mem)
    let back := Foreign.returnedWords raw values status reported
    let slots := restoreArgs (moveArgs f.slots [i]) [i] (restoreParents parents back)
    return (values[0]!, .next { f with slots, pc := if status then yes else no } [] mem)
  | _ => return (none, ← advance p {} f [] mem)

inductive Run (next : Frame → Memory → Result (Option Value × Next)) :
    Frame → Memory → List Value → Bool → Option Value → Option Value → Memory → Prop where
  | ret (did : next f m = .ok (none, .stop (.returned ok slots) final)) :
      Run next f m [] ok slots[0]! slots[1]! final
  | more (did : next f m = .ok (arg, .next g [] after))
      (rest : Run next g after later ok old new final) :
      Run next f m (arg.toList ++ later) ok old new final

private theorem Run.unique (l : Run next f m trace ok old new final)
    (r : Run next f m trace' ok' old' new' final') :
    trace = trace' ∧ ok = ok' ∧ old = old' ∧ new = new' ∧ final = final' := by
  induction l generalizing trace' ok' old' new' final' with
  | ret left =>
    cases r with
    | ret right => rw [left] at right; cases right; simp
    | more right _ => rw [left] at right; cases right
  | more left _ ih =>
    cases r with
    | ret right => rw [left] at right; cases right
    | more right rest =>
      rw [left] at right
      cases right
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih rest
      simp

private def atPc (proc : CheckedProc) (pc : Nat) (a b v f r : Option Value) : Frame :=
  ⟨proc, pc, #[a, b, v, f, r]⟩

private def dropMemory (s : Slots) (m : Memory) (i : Nat) : Memory :=
  match runOp {} s m (.drop i) with | .ok e => e.mem | .error _ => m

set_option maxRecDepth 3000 in
set_option maxHeartbeats 480000 in
theorem selected (p : Checked) (raw : Proc) (proc : CheckedProc) (code : proc.code = authorizeCode)
    (id answer : UInt64) (mem : Memory) (status : Bool) (reported : Nat → UInt64) :
    ∃ final, Run (step p raw status reported) (start proc id answer) mem [.word id] status
      (if status then none else some (held id answer))
      (if status then some (.record [held id answer]) else none) final := by
  let c := proc
  let h := some (held id answer)
  let v := some (Value.reference (held id answer))
  let w := some (Value.reference (.word id))
  let n := some (Value.word id)
  let out := (Foreign.returnedWords raw #[n] status reported)[0]!
  let afterField := dropMemory #[h, none, v, w, n] mem 3
  refine ⟨dropMemory #[h, none, v, none, n] afterField 2, ?_⟩
  refine Run.more (arg := none) (g := atPc c 1 h none v none none) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
  refine Run.more (arg := none) (g := atPc c 2 h none v w none) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
  refine Run.more (arg := none) (g := atPc c 3 h none v w n) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
  refine Run.more (arg := none) (g := atPc c 4 h none v none n) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
  refine Run.more (arg := none) (g := atPc c 5 h none none none n) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
  cases status
  · refine Run.more (arg := n) (g := atPc c 8 h none none none out) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
    apply Run.ret (slots := #[h, none, none, none, out])
    simp only [step, atPc, start, c, code, advance] <;> rfl
  · refine Run.more (arg := n) (g := atPc c 6 h none none none out) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
    refine Run.more (arg := none) (g := atPc c 7 none (some (.record [held id answer])) none none out) (by simp only [step, atPc, start, c, code, advance] <;> rfl) ?_
    apply Run.ret (slots := #[none, some (.record [held id answer]), none, none, out])
    simp only [step, atPc, start, c, code, advance] <;> rfl

structure Source where
  program : Checked
  caller : CheckedProc
  proc : CheckedProc
  raw : Proc
  resolve : findProc program "authorize" = .ok proc
  localBody : proc.decl.nativeLeaf.isSome = false
  retry : caller.code[4]? = some (.step (.call "authorize" [] [4, 5] []) 5 4)
  release : caller.code[5]? = some (.step (.call "release" [] [5, 1] []) 6 7)
  body : proc.code = authorizeCode
  locals : VacantLocals proc 3

private def sources := [("drive.vive", include_str "drive.vive"),
                        ("ticket.vive", include_str "ticket.vive")]

private def certify (p : Checked) (proc : CheckedProc) (resolution : findProc p "authorize" = .ok proc) : Result Source := do
  let raw := (← findProc p "raw_permission").decl
  let caller ← findProc p "drive"
  unless raw.foreignSymbol == some "vc_wait_for_release" && raw.args.length == 1 && Foreign.retainedInput raw 0 do
    throw "authorization provider is not the retained word leaf"
  let some ⟨body⟩ := recognize proc.code | throw "authorization body is outside the certified slice"
  match retry : (caller.code[4]? : Option Instr), release : (caller.code[5]? : Option Instr) with
  | some (IR.Instruction.step (Vive.Core.Op.call "authorize" [] [4, 5] []) 5 4),
    some (IR.Instruction.step (Vive.Core.Op.call "release" [] [5, 1] []) 6 7) =>
      if locals : VacantLocals proc 3 then
        if localBody : proc.decl.nativeLeaf.isSome = false then
          return ⟨p, caller, proc, raw, resolution, localBody, retry, release, body, locals⟩
        else throw "authorization body is foreign"
      else throw "authorization entry frame differs"
  | _, _ => throw "authorization retry or release continuation differs"

def fromSource : Result Source := do
  let p ← Vive.Compiler.fromFiles {texts := sources}
  match h : findProc p "authorize" with
  | .ok proc => certify p proc h
  | .error e => throw e

theorem checkedEntry (s : Source) (id answer : UInt64) (m : Memory) (status : Bool)
    (reported : Nat → UInt64) :
    ∃ final, Run (step s.program s.raw status reported) (frame s.proc #[some (held id answer), none]) m
      [.word id] status (if status then none else some (held id answer))
      (if status then some (.record [held id answer]) else none) final := by
  have entry : frame s.proc #[some (held id answer), none] = start s.proc id answer := by
    simp only [frame, entry_vacant_locals s.locals, start]
    rfl
  rw [entry]
  exact selected _ _ _ s.body _ _ _ _ _

private def callFrame (s : Source) (key id answer : UInt64) : Frame :=
  ⟨s.caller, 4, #[some (.word key), none, none, none, some (held id answer), none]⟩

private def link (s : Source) (key id answer : UInt64) : Continuation :=
  ⟨{ callFrame s key id answer with slots := moveArgs (callFrame s key id answer).slots [4,5] },
    [4,5], [], 5, 4⟩

theorem callerEnters (s : Source) (key id answer : UInt64) (m : Memory) :
    Machine.advance s.program {} (callFrame s key id answer) [] m =
      .ok (.next (frame s.proc #[some (held id answer), none]) [link s key id answer] m) := by
  simp only [Machine.advance, callFrame, s.retry, prepare_empty, s.resolve, bind, Except.bind, s.localBody]
  rfl

/-- A concrete return restores the first two formal slots. Refusal returns to
    the same call site. Success selects the actual release instruction. -/
theorem callerReturns (s : Source) (key id answer : UInt64) (slots : Slots) (m : Memory)
    (pc : Nat) (status : Bool) (ret : s.proc.code[pc]? = some (.ret status)) :
    Machine.advance s.program {} ⟨s.proc, pc, slots⟩ [link s key id answer] m =
      .ok (.next ⟨s.caller, if status then 5 else 4,
        #[some (.word key), none, none, none, slots[0]!, slots[1]!]⟩ [] m) := by
  simp only [Machine.advance, ret]
  rfl

open Vive.TaskProtocol

def encoded (b : Bool) : UInt64 := if b then 1 else 0

/-- The concrete refusal is an observed attempt. On the projected protocol
    history it is one unchanged wait. The grant wraps the original value and
    records permission for that id. The provider supplies external effects. -/
theorem agrees (s : Source) (id : UInt64) (b status : Bool) (m : Memory) (reported : Nat → UInt64) :
    (∃ final, Run (step s.program s.raw status reported) (frame s.proc #[some (held id (encoded b)), none]) m
      [.word id] status (if status then none else some (held id (encoded b)))
      (if status then some (.record [held id (encoded b)]) else none) final) ∧
    advance (PendingClose.invoke id.toNat) (.reaper (PendingClose.finish b))
      (PendingClose.image id.toNat (.answered b)) (if status then some true else none) =
      some (if status then .more (.reaper (PendingClose.release b)) (PendingClose.image id.toNat (.permitted b))
            else .more (.reaper (PendingClose.finish b)) (PendingClose.image id.toNat (.answered b))) := by
  constructor
  · exact checkedEntry ..
  · cases status <;> rfl

/-- Recover the counterpart in the task model from an observed concrete
    return. The status is shared with the provider, while the trace and the
    two output slots are determined by the actual local execution. -/
theorem observed (s : Source) (id : UInt64) (b status : Bool) (m : Memory) (reported : Nat → UInt64)
    (run : Run (step s.program s.raw status reported) (frame s.proc #[some (held id (encoded b)), none])
      m trace returned old ready final) :
    trace = [.word id] ∧ returned = status ∧
    ((returned = false ∧ old = some (held id (encoded b)) ∧ ready = none ∧
       Vive.TaskProtocol.advance (PendingClose.invoke id.toNat) (.reaper (PendingClose.finish b))
         (PendingClose.image id.toNat (.answered b)) none =
         some (.more (.reaper (PendingClose.finish b)) (PendingClose.image id.toNat (.answered b)))) ∨
     (returned = true ∧ old = none ∧ ready = some (.record [held id (encoded b)]) ∧
       Vive.TaskProtocol.advance (PendingClose.invoke id.toNat) (.reaper (PendingClose.finish b))
         (PendingClose.image id.toNat (.answered b)) (some true) =
         some (.more (.reaper (PendingClose.release b)) (PendingClose.image id.toNat (.permitted b))))) := by
  obtain ⟨⟨_, expected⟩, projected⟩ := agrees s id b status m reported
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := run.unique expected
  cases returned <;> simp_all

/-- Visits to the checked authorization call. Its actual returned status
    selects the successor. On refusal the next visit uses the returned slots
    and memory, without assuming which holder or word it will find. -/
inductive Trials (s : Source) (reported : Nat → UInt64) :
    Slots → List Bool → Memory → Memory → List Value → Option Value → Option Value → Prop where
  | waiting : Trials s reported #[old, new] [] m m [] old new
  | grant (run : Run (step s.program s.raw status reported) (frame s.proc input)
        m offered true old new final) :
      Trials s reported input [status] m final offered old new
  | refuse (run : Run (step s.program s.raw status reported) (frame s.proc input)
        m offered false restored vacant after)
      (rest : Trials s reported #[restored, vacant] tail after final later old new) :
      Trials s reported input (status :: tail) m final (offered ++ later) old new

private theorem prependRefusals (s : Source) (id answer : UInt64) (reported : Nat → UInt64)
    (base : ∀ m, ∃ f, Trials s reported #[some (held id answer), none] tail m f seen old new) (n : Nat) :
    ∀ m, ∃ f, Trials s reported #[some (held id answer), none] (List.replicate n false ++ tail) m f
        (List.replicate n (.word id) ++ seen) old new := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro m
    obtain ⟨after, call⟩ := checkedEntry s id answer m false reported
    obtain ⟨final, rest⟩ := ih after
    exact ⟨final, by simpa [List.replicate_succ] using Trials.refuse call rest⟩

private def follow (id : Nat) : List (Option Bool) → Cursor PendingClose.Op Bool → PendingClose.Wire →
    Option (Cursor PendingClose.Op Bool × PendingClose.Wire)
  | [], cursor, w => some (cursor, w)
  | response :: rest, cursor, w => do
    let .more next after ← Vive.TaskProtocol.advance (PendingClose.invoke id) cursor w response | none
    follow id rest next after

private theorem waitPrefix (id : Nat) (b : Bool) (n : Nat) (tail : List (Option Bool)) :
    follow id (List.replicate n none ++ tail) (.reaper (PendingClose.finish b)) (PendingClose.image id (.answered b)) =
      follow id tail (.reaper (PendingClose.finish b)) (PendingClose.image id (.answered b)) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using ih

private def projected (s : List Bool) : List (Option Bool) := s.map (fun x => if x then some true else none)

private def Endpoint (id : UInt64) (b : Bool) (statuses : List Bool) (old ready : Option Value) :=
  let result := follow id.toNat (projected statuses) (.reaper (PendingClose.finish b))
    (PendingClose.image id.toNat (.answered b))
  (old = some (held id (encoded b)) ∧ ready = none ∧
    result = some (.reaper (PendingClose.finish b), PendingClose.image id.toNat (.answered b))) ∨
  (old = none ∧ ready = some (.record [held id (encoded b)]) ∧
    result = some (.reaper (PendingClose.release b), PendingClose.image id.toNat (.permitted b)))

/-- Every completed local trace offers the same ID on each visit. Its
    returned owner slots agree with running the projected task responses. -/
theorem Trials.projects (s : Source) (id : UInt64) (b : Bool) (reported : Nat → UInt64)
    (trials : Trials s reported input statuses m final seen old ready)
    (initial : input = #[some (held id (encoded b)), none]) :
    seen = List.replicate statuses.length (.word id) ∧ Endpoint id b statuses old ready := by
  induction trials with
  | waiting =>
    simp at initial
    obtain ⟨rfl, rfl⟩ := initial
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | grant run =>
    rw [initial] at run
    obtain ⟨rfl, rfl, bad | ⟨_, rfl, rfl, _⟩⟩ := observed _ _ _ _ _ _ run
    · cases bad.1
    · exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | refuse run _ ih =>
    rw [initial] at run
    obtain ⟨rfl, rfl, ⟨_, rfl, rfl, _⟩ | bad⟩ := observed _ _ _ _ _ _ run
    · obtain ⟨rfl, endState⟩ := ih rfl
      exact ⟨by simp [List.replicate_succ], endState⟩
    · cases bad.1

theorem retries (s : Source) (id : UInt64) (b : Bool) (m : Memory) (n : Nat) (reported : Nat → UInt64) :
    (∃ final, Trials s reported #[some (held id (encoded b)), none] (List.replicate n false) m final
      (List.replicate n (.word id)) (some (held id (encoded b))) none) ∧
    (∃ final, Trials s reported #[some (held id (encoded b)), none] (List.replicate n false ++ [true]) m final
      (List.replicate n (.word id) ++ [.word id]) none (some (.record [held id (encoded b)]))) ∧
    follow id.toNat (List.replicate n none) (.reaper (PendingClose.finish b)) (PendingClose.image id.toNat (.answered b)) =
      some (.reaper (PendingClose.finish b), PendingClose.image id.toNat (.answered b)) ∧
    follow id.toNat (List.replicate n none ++ [some true]) (.reaper (PendingClose.finish b))
      (PendingClose.image id.toNat (.answered b)) =
      some (.reaper (PendingClose.release b), PendingClose.image id.toNat (.permitted b)) := by
  constructor
  · simpa using prependRefusals s id (encoded b) reported (tail := []) (seen := []) (fun m => ⟨m, .waiting⟩) n m
  constructor
  · apply prependRefusals s id (encoded b) reported (tail := [true]) _ n m
    intro before
    obtain ⟨after, call⟩ := checkedEntry s id (encoded b) before true reported
    exact ⟨after, .grant call⟩
  constructor
  · simpa using waitPrefix id.toNat b n []
  · rw [waitPrefix]
    rfl

end PermissionStep

#eval show IO Unit from do
  let s ← IO.ofExcept PermissionStep.fromSource
  IO.println s!"checked {s.proc.decl.name}: {s.proc.code.size} instructions, provider {s.raw.foreignSymbol}"
#print axioms PermissionStep.agrees
#print axioms PermissionStep.observed
#print axioms PermissionStep.callerEnters
#print axioms PermissionStep.callerReturns
#print axioms PermissionStep.Trials.projects
#print axioms PermissionStep.retries
