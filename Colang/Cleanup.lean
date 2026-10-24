import Colang.Resource

/-!
# Lowering a cleanup join

A finite branch tree decides whether to finish one owner. Every path that
reaches the join calls the same opaque continuation; it may return normally,
fail or be cancelled. A path can also be cancelled inside the prefix. The
source observes terminal actions and their cause. The target keeps the handle
and erases its policy. It carries one live bit across a join only when both
incoming states are reachable.
-/

namespace Colang.Cleanup

open Resource (Policy ExitKind Terminal Decision fallback)

/-- The leaf chooses whether its incoming owner survives to the join. -/
inductive Prefix where
  | keep | finish | branch (left right : Prefix)
  deriving Repr

def Prefix.choose (p : Prefix) (path : List Decision) : Option Bool :=
  if path.head? = some .interrupt then none else
  match p with
  | .keep => some true
  | .finish => some false
  | .branch l r =>
    if path.head? = some .right then r.choose path.tail else l.choose path.tail

def Prefix.may : Prefix → Bool → Bool
  | .keep, b => b
  | .finish, b => !b
  | .branch l r, b => l.may b || r.may b

private theorem choice_possible (p : Prefix) (b : Bool) :
    p.may b = true ↔ ∃ path, p.choose path = some b := by
  induction p with
  | keep =>
    cases b <;> simp [Prefix.may]
    · intro path
      simp [Prefix.choose]
    · exact ⟨[], rfl⟩
  | finish =>
    cases b <;> simp [Prefix.may]
    · exact ⟨[], rfl⟩
    · intro path
      simp [Prefix.choose]
  | branch l r il ir =>
    simp only [Prefix.may, Bool.or_eq_true, il, ir]
    constructor
    · rintro (⟨path, h⟩ | ⟨path, h⟩)
      · exact ⟨.left :: path, by simpa [Prefix.choose] using h⟩
      · exact ⟨.right :: path, by simpa [Prefix.choose] using h⟩
    · rintro ⟨path, h⟩
      simp only [Prefix.choose] at h
      split at h
      · contradiction
      · split at h
        · exact Or.inr ⟨_, h⟩
        · exact Or.inl ⟨_, h⟩

inductive Mode where
  | dead | live | mixed
  deriving DecidableEq, Repr

def classify (p : Prefix) : Mode :=
  if !p.may true then .dead else if !p.may false then .live else .mixed

/-- No per-owner flag in the live and dead cases. The terminal action itself
    (e.g. closing a file descriptor) always remains observable. -/
def Carry : Mode → Type
  | .mixed => Bool
  | .live | .dead => Unit

def pack : (m : Mode) → Bool → Carry m
  | .mixed, b => b
  | .dead, _ => ()
  | .live, _ => ()

def unpack : (m : Mode) → Carry m → Bool
  | .mixed, bit => bit
  | .dead, _ => false
  | .live, _ => true

private theorem recover (p : Prefix) (path : List Decision) (b : Bool)
    (h : p.choose path = some b) : unpack (classify p) (pack (classify p) b) = b := by
  have possible := (choice_possible p b).mpr ⟨path, h⟩
  cases m : classify p with
  | mixed => rfl
  | dead | live =>
    cases b <;> cases ht : p.may true <;> cases hf : p.may false <;>
      simp_all [classify, pack, unpack]

/-- Operations and carry assignment in the compiled prefix. -/
inductive Code (mode : Mode) where
  | arrive (finish : Bool) (carry : Carry mode)
  | branch (left right : Code mode)

def lower (m : Mode) : Prefix → Code m
  | .keep => .arrive false (pack m true)
  | .finish => .arrive true (pack m false)
  | .branch l r => .branch (lower m l) (lower m r)

def Code.execute (c : Code m) (path : List Decision) : Option (Bool × Carry m) :=
  if path.head? = some .interrupt then none else
  match c with
  | .arrive finish carry => some (finish, carry)
  | .branch l r =>
    if path.head? = some .right then r.execute path.tail else l.execute path.tail

/-- The target tests the selected child's interrupt before the branch. This
    shares the interrupt handler in both arms. Reading the current decision
    for branch selection has no side effect. -/
def Code.body (c : Code m) (path : List Decision) : Option (Bool × Carry m) :=
  match c with
  | .arrive finish carry => some (finish, carry)
  | .branch l r =>
    if path.tail.head? = some .interrupt then none else
    if path.head? = some .right then r.body path.tail else l.body path.tail

def Code.hoisted (c : Code m) (path : List Decision) : Option (Bool × Carry m) :=
  if path.head? = some .interrupt then none else c.body path

theorem hoist_correct (c : Code m) (path : List Decision) :
    c.hoisted path = c.execute path := by
  induction c generalizing path with
  | arrive => rfl
  | branch l r il ir =>
    by_cases top : path.head? = some .interrupt
    · simp [Code.hoisted, Code.execute, top]
    · by_cases right : path.head? = some .right
      · simpa [Code.hoisted, Code.body, Code.execute, top, right] using ir path.tail
      · simpa [Code.hoisted, Code.body, Code.execute, top, right] using il path.tail

private theorem lower_prefix (p : Prefix) (m : Mode) (path : List Decision) :
    (lower m p).execute path = (p.choose path).map (fun b => (!b, pack m b)) := by
  induction p generalizing path with
  | keep | finish =>
    simp only [lower, Code.execute, Prefix.choose]
    split <;> rfl
  | branch l r il ir =>
    simp only [lower, Code.execute, Prefix.choose]
    split
    · rfl
    · split
      · exact ir _
      · exact il _

inductive Event where
  | finish (handle : Nat)
  | work (returned : ExitKind)
  | cleanup (handle : Nat) (reason : ExitKind) (action : Terminal)
  deriving DecidableEq, Repr

abbrev Result := Option (ExitKind × List Event)

/-- Reference rule for leaving the scope with one live owner. Its clauses
    independently specify the permissible terminal event for each exit. -/
private def sourceClose (p : Policy) (fd : Nat) : ExitKind → Result
  | .normal => match p with
    | .auto => some (.normal, [.cleanup fd .normal .dispose])
    | .mustFinish => none
  | .failure => match p with
    | .auto => some (.failure, [.cleanup fd .failure .dispose])
    | .mustFinish => some (.failure, [.cleanup fd .failure .abort])
  | .cancel => match p with
    | .auto => some (.cancel, [.cleanup fd .cancel .dispose])
    | .mustFinish => some (.cancel, [.cleanup fd .cancel .abort])

private def precede (events : List Event) (rest : Result) : Result :=
  rest.map fun (k, trace) => (k, events ++ trace)

/-- Operational specification. Cancellation before the join bypasses work.
    Cancellation returned by work can occur after the early finish. -/
def source (policy : Policy) (fd : Nat) (p : Prefix) (path : List Decision) (work : ExitKind) :
    Result :=
  match p.choose path with
  | none => sourceClose policy fd .cancel
  | some true => precede [.work work] (sourceClose policy fd work)
  | some false => some (work, [.finish fd, .work work])

private def targetClose (policy : Policy) (fd : Nat) (k : ExitKind) : Result := do
  let action ← fallback policy k
  return (k, [.cleanup fd k action])

private theorem close_correct (policy : Policy) (fd : Nat) (k : ExitKind) :
    targetClose policy fd k = sourceClose policy fd k := by
  cases policy <;> cases k <;> rfl

structure Lowered where
  mode : Mode
  prefixCode : Code mode
  policy : Policy

def compile (policy : Policy) (p : Prefix) : Lowered :=
  ⟨classify p, lower (classify p) p, policy⟩

/-- The suffix consumes a single statically selected representation. The
    policy and mode are compile-time parameters in the emitter below. -/
def Lowered.run (t : Lowered) (fd : Nat) (path : List Decision) (work : ExitKind) : Result :=
  match t.prefixCode.hoisted path with
  | none => targetClose t.policy fd .cancel
  | some (finish, carry) =>
    let events := (if finish then [.finish fd] else []) ++ [Event.work work]
    let rest := if unpack t.mode carry then targetClose t.policy fd work else some (work, [])
    precede events rest

/-- Observations include the file identity, order of calls, and the exit kind
    of automatic disposal or abort. The unchecked missing-finish fault also
    agrees. The suffix is shared by all incoming paths. -/
theorem compile_correct (policy : Policy) (fd : Nat) (p : Prefix)
    (path : List Decision) (work : ExitKind) :
    (compile policy p).run fd path work = source policy fd p path work := by
  simp only [compile, Lowered.run, hoist_correct, lower_prefix, source, close_correct]
  cases h : p.choose path with
  | none => rfl
  | some b =>
    have decoded := recover p path b h
    cases b <;> simp [decoded, precede]

/-- The signature of the common call lists possible exits. A still-live owner
    requires an available fallback for each of them. -/
def admits (policy : Policy) (p : Prefix) (exits : List ExitKind) : Bool :=
  exits.all fun k => !p.may true || (fallback policy k).isSome

private theorem close_some (policy : Policy) (fd : Nat) (k : ExitKind) :
    (sourceClose policy fd k).isSome = (fallback policy k).isSome := by
  cases policy <;> cases k <;> rfl

/-- Admission is sound and complete within this fragment, whose opaque result
    may vary independently of the incoming path. -/
theorem admits_iff_no_fault (policy : Policy) (fd : Nat) (p : Prefix) (exits : List ExitKind) :
    admits policy p exits = true ↔ ∀ k ∈ exits, ∀ path,
      ((compile policy p).run fd path k).isSome = true := by
  simp only [admits, List.all_eq_true, compile_correct]
  constructor
  · intro ok k member path
    have allows := ok k member
    cases step : p.choose path with
    | none => cases policy <;> simp [source, step, sourceClose]
    | some b =>
      cases b with
      | false => simp [source, step]
      | true =>
        have possible := (choice_possible p true).mpr ⟨path, step⟩
        simpa [source, step, precede, close_some, possible] using allows
  · intro runs k member
    cases may : p.may true with
    | false => rfl
    | true =>
      obtain ⟨path, step⟩ := (choice_possible p true).mp may
      simpa [source, step, precede, close_some] using runs k member path

/-- A mixed join has both a consumed and a retained incoming state. With the
    same suffix result, a fixed cleanup trace cannot implement both. The bit
    can also be carried in a sentinel, branch condition or distinct code path. -/
theorem mixed_needs_information (p : Prefix) (mixed : classify p = .mixed)
    (fd : Nat) (k : ExitKind) :
    ¬ ∃ trace : List Event, ∀ path b, p.choose path = some b →
      trace = if b then [.cleanup fd k .dispose] else [] := by
  have h : p.may true = true ∧ p.may false = true := by
    cases ht : p.may true <;> cases hf : p.may false <;> simp_all [classify]
  obtain ⟨livePath, live⟩ := (choice_possible p true).mp h.1
  obtain ⟨deadPath, dead⟩ := (choice_possible p false).mp h.2
  rintro ⟨trace, same⟩
  have hasClose := same livePath true live
  have noClose := same deadPath false dead
  simp_all

def Prefix.program : Prefix → Resource.Program
  | .keep => .skip
  | .finish => .act (.finish 0)
  | .branch l r => .branch l.program r.program

/-- Record the choices a Resource oracle makes down the selected tree path. -/
def Prefix.path (p : Prefix) (oracle : Resource.Oracle) (node : Nat) : List Decision :=
  oracle node :: match p with
    | .keep | .finish => []
    | .branch l r =>
      if oracle node = .right then r.path oracle (2 * node + 1) else l.path oracle (2 * node)

private def consumed (outer : Resource.Machine) : Resource.Machine :=
  { outer with slots := none :: outer.slots, nextId := outer.nextId + 1,
               receipts := ⟨outer.nextId, .finish⟩ :: outer.receipts }

private theorem prefix_machine (p : Prefix) (policy : Policy) (outer : Resource.Machine)
    (oracle : Resource.Oracle) (node : Nat) :
    Resource.run p.program (outer.enter (some policy)) oracle node =
    match p.choose (p.path oracle node) with
    | none => some (.cancel, outer.enter (some policy))
    | some true => some (.normal, outer.enter (some policy))
    | some false => some (.normal, consumed outer) := by
  induction p generalizing node with
  | keep | finish =>
    cases h : oracle node <;> simp [Prefix.program, Resource.run, h, Prefix.choose, Prefix.path,
      Resource.Machine.enter, consumed, Resource.Machine.exec]
  | branch l r il ir =>
    cases h : oracle node <;>
      simp [Prefix.program, Resource.run, h, Prefix.choose, Prefix.path, il, ir]

private def asReceipt : Event → Option Resource.Receipt
  | .finish fd => some ⟨fd, .finish⟩
  | .cleanup fd _ act => some ⟨fd, act⟩
  | .work _ => none

/-- Projection to the scoped resource machine. Enter a scope in any parent,
    execute its ordinary resource syntax, resolve the independent work call,
    and pop on its outcome. This preserves the parent's slots and all older
    receipts. The backend receives the already-acquired handle. -/
theorem machine_correct (policy : Policy) (outer : Resource.Machine) (p : Prefix)
    (oracle : Resource.Oracle) (node : Nat) (work : ExitKind) :
    ((compile policy p).run outer.nextId (p.path oracle node) work).map
      (fun (k, events) =>
        (k, { outer with
          nextId := outer.nextId + 1
          receipts := events.filterMap asReceipt ++ outer.receipts })) =
    (do
      let (k, m) ← Resource.run p.program (outer.enter (some policy)) oracle node
      let out := if k = .normal then work else k
      let m' ← m.pop out
      return (out, m')) := by
  rw [compile_correct, prefix_machine]
  cases h : p.choose (p.path oracle node) with
  | none =>
    cases policy <;> simp [source, h, Resource.Machine.enter, Resource.Machine.pop, sourceClose,
      asReceipt, fallback]
  | some b =>
    cases b <;> cases policy <;> cases work <;>
      simp [source, h, Resource.Machine.enter, consumed, Resource.Machine.pop, sourceClose,
        precede, asReceipt, fallback]

private def cCleanup (policy : Policy) (kind : String) : String :=
  match policy with
  | .auto => s!"resource_dispose(fd, {kind});"
  | .mustFinish => s!"if ({kind} == 0) return 3; resource_abort(fd, {kind});"

/-- Only mixed incoming states emit a carry assignment. -/
private def cCarry : (m : Mode) → Carry m → List String
  | .mixed, b => [if unpack .mixed b then "live = 1;" else "live = 0;"]
  | .live, _ | .dead, _ => []

private def cInterrupt (depth : Nat) (indent : String) : String :=
  indent ++ s!"if (choices[{depth}] == 2) goto cleanup;"

private def emitBody (c : Code mode) (depth : Nat) (indent : String) :
    List String :=
  match c with
  | .arrive finish carry =>
    ((if finish then ["resource_finish(fd);"] else []) ++ cCarry mode carry).map (indent ++ ·)
  | .branch l r =>
    [cInterrupt (depth + 1) indent, indent ++ s!"if (choices[{depth}] == 1) " ++ "{"] ++
    emitBody r (depth + 1) (indent ++ "  ") ++ [indent ++ "} else {"] ++
    emitBody l (depth + 1) (indent ++ "  ") ++ [indent ++ "}"]

/-- Emit the small target IR. ABI choices encode left/right/interrupt as 0/1/2.
    The array covers the chosen depth; work returns a normal/failure/cancel
    code 0/1/2. Code 3 denotes an attempted mandatory successful exit. -/
def Lowered.emitC (t : Lowered) (name : String) : String :=
  let header := [
    "extern void resource_finish(unsigned fd);",
    "extern void resource_dispose(unsigned fd, unsigned reason);",
    "extern void resource_abort(unsigned fd, unsigned reason);",
    "extern unsigned resource_work(unsigned result);",
    s!"unsigned {name}(unsigned fd, const unsigned char *choices, unsigned result) " ++ "{"]
  let carry := if t.mode = .mixed then ["  unsigned char live;"] else []
  let bypass := match t.mode with
    | .dead => ["  return out;"]
    | .live => []
    | .mixed => ["  if (!live) return out;"]
  String.intercalate "\n" (header ++ ["  unsigned out = 2;"] ++ carry ++ [cInterrupt 0 "  "] ++
    emitBody t.prefixCode 0 "  " ++ ["  out = resource_work(result);"] ++ bypass ++
    ["cleanup:", "  " ++ cCleanup t.policy "out", "  return out;", "}", ""])

end Colang.Cleanup
