import Colang.CounterMachine
import Colang.Language

/-!
Compile each node of a counter machine to one common-language instruction.
The callee is a separately defined stack primitive. Its result comes from
the contents of a stack and is independent of the scheduler's branch bit.
The negative arm of a push returns allocation failure to the caller.
The unary encoding uses one cell per unit of counter value.

The universal two-counter instruction set is given in Definition 2 and
Theorem 6 of [Dudenhefner](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
-/
namespace Colang.Universality

abbrev Instruction (r : Nat) := Language.Instr (StackOp r) Empty
abbrev Program (r : Nat) := Language.Program Unit (StackOp r) Empty
abbrev State (r : Nat) := Language.Machine (Stacks r) Empty

def runtime (bound : Option Nat) : Language.Runtime (Stacks r) (StackOp r) Empty Unit Unit where
  prim op xs _ _ := (invoke bound op xs).map fun (out, next) => .next out next ()
  split := nofun
  join := nofun

def rules (r : Nat) : Language.Rules Unit (StackOp r) Empty where
  prim op _ := match op with
    | .push _ | .pop _ => some (some (), some ())
    | .peek _ => none
  split := nofun
  join := nofun
  fits _ _ := true

def InBudget (limit : Option Nat) (xs : Stacks r) : Prop :=
  match limit with
  | none => True
  | some n => ∀ i, (xs i).length ≤ n

def model (limit : Option Nat) : Language.Model Unit Unit (Stacks r) Empty Unit where
  rep _ _ xs _ := InBudget limit xs
  world _ := True
  family := nofun
  acts _ _ _ := True
  tolerates _ _ _ := True

private theorem safe_push (xs : Stacks r) (i : Fin r) (safe : InBudget limit xs) :
    ∃ b ys, invoke limit (.push i) xs = some (b, ys) ∧ InBudget limit ys := by
  cases limit with
  | none => exact ⟨_, _, rfl, trivial⟩
  | some cap =>
    by_cases room : (xs i).length < cap
    · refine ⟨true, put xs i (() :: xs i), by simp [invoke, room], ?_⟩
      intro j
      by_cases eq : j = i
      · subst j; simpa [put] using room
      · simpa [put, eq] using safe j
    · exact ⟨false, _, by simp [invoke, room], safe⟩

private theorem safe_pop (xs : Stacks r) (i : Fin r) (safe : InBudget limit xs) :
    ∃ b ys, invoke limit (.pop i) xs = some (b, ys) ∧ InBudget limit ys := by
  cases h : xs i with
  | nil => exact ⟨false, _, by simp [invoke, h], safe⟩
  | cons x tail =>
    refine ⟨true, put xs i tail, by simp [invoke, h], ?_⟩
    cases limit with
    | none => trivial
    | some cap =>
      intro j
      by_cases eq : j = i
      · subst j
        have hi := safe i
        simp [put, h] at hi ⊢
        omega
      · simpa [put, eq] using safe j

/-- The same library satisfies the common language's execution laws with a
capacity or with unrestricted growth. Neither scheduler outcomes nor machine
instructions are hidden in the stack representation. -/
theorem stack_laws (r : Nat) (bound : Option Nat) :
    Language.Laws (rules r) (runtime bound) (model bound) where
  widen := fun _ h => h
  refl _ _ := trivial
  stable := fun _ h => h
  descend := by intros; exact Empty.elim ‹Empty›
  left := by intros; exact Empty.elim ‹Empty›
  right := by intros; exact Empty.elim ‹Empty›
  primitive := by
    intro op t outs d xs g e admitted safe _
    have call : ∃ b ys, invoke bound op xs = some (b, ys) ∧ InBudget bound ys := by
      cases op with
      | peek i => simp [rules] at admitted
      | push i => exact safe_push xs i safe
      | pop i => exact safe_pop xs i safe
    have shape : outs = (some (), some ()) := by cases op <;> simp_all [rules]
    obtain ⟨b, ys, taken, valid⟩ := call
    refine Or.inr ⟨b, ys, (), (), by simp [runtime, taken], ?_, valid, trivial, trivial⟩
    cases b <;> simp [shape, Language.pick]
  partition := by intros; exact Empty.elim ‹Empty›
  recombine := by intros; exact Empty.elim ‹Empty›

private def emit (haltInstr : Instruction r) : Instr r n → Instruction r
  | .halt => haltInstr
  | .inc reg dest => .prim (.push reg) dest.val n
  | .dec reg z pos => .prim (.pop reg) pos.val z.val

private def proc (g : Graph r n) (haltInstr : Instruction r) : Language.Proc Unit (StackOp r) Empty :=
  ⟨(), ((), ()), List.ofFn (fun pc => ((), emit haltInstr (g pc))) ++ [((), .ret false)]⟩

def compileWith (g : Graph r n) (haltInstr : Instruction r) : Program r := [proc g haltInstr]

def compile (g : Graph r n) : Program r := compileWith g (.ret true)

def encode (c : Config r n) : State r := match c.pc with
  | none => .returned true (encodeRegs c.regs)
  | some pc => .active 0 pc.val (encodeRegs c.regs)

private theorem block_at (g : Graph r n) (h : Instruction r) (pc : Fin n) :
    (proc g h).blocks[pc.val]? = some ((), emit h (g pc)) := by
  change (List.ofFn _ ++ _)[pc.val]? = _
  rw [List.getElem?_append_left (by simp [pc.isLt])]
  simp [List.getElem?_ofFn, pc.isLt]

private theorem oom_at (g : Graph r n) (h : Instruction r) :
    (proc g h).blocks[n]? = some ((), .ret false) := by
  change (List.ofFn _ ++ _)[n]? = _
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem edge_ok (g : Graph r n) (h : Instruction r) (i : Nat) (hi : i ≤ n) :
    Language.edge (rules r) (proc g h) () i = true := by
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · simp [Language.edge, block_at g h ⟨i,lt⟩, rules]
  · simp [Language.edge, oom_at, rules]

theorem compile_accepted (g : Graph r n) : Language.check (rules r) (compile g) = true := by
  simp only [compile, compileWith, Language.check, List.all_cons, List.all_nil, Bool.and_true,
    edge_ok g (.ret true) 0 (Nat.zero_le _), Bool.true_and, List.all_eq_true]
  intro block member
  rcases List.mem_append.mp member with main | oom
  · obtain ⟨pc, rfl⟩ := List.mem_ofFn.mp main
    cases ins : g pc with
    | halt => rfl
    | inc i next =>
      simp [emit, ins, Language.checkBlock, rules, Language.both, Language.pick]
      exact ⟨edge_ok _ _ _ (Nat.le_of_lt next.isLt), edge_ok _ _ _ (Nat.le_refl _)⟩
    | dec i z pos =>
      simp [emit, ins, Language.checkBlock, rules, Language.both, Language.pick]
      exact ⟨edge_ok _ _ _ (Nat.le_of_lt pos.isLt), edge_ok _ _ _ (Nat.le_of_lt z.isLt)⟩
  · have eq : block = ((), .ret false) := by simpa using oom
    subst block; rfl

private theorem fetch_at (g : Graph r n) (h : Instruction r) (pc : Fin n) :
    Language.fetch (Language.erase (compileWith g h)) 0 pc.val = some (emit h (g pc)) := by
  simp [Language.fetch, Language.erase, compileWith, block_at]

private theorem fetch_oom (g : Graph r n) (h : Instruction r) :
    Language.fetch (Language.erase (compileWith g h)) 0 n = some (.ret false) := by
  simp [Language.fetch, Language.erase, compileWith, oom_at]

/-- The only special instruction chosen by `compileWith` is the one for halt.
Both machine states use the actual registers and control labels. -/
private theorem compiled_step (g : Graph r n) (c : Config r n) (h : Instruction r)
    (bound : Option Nat) (turn : Language.Turn Unit)
    (room : ∀ pc i next, c.pc = some pc → g pc = .inc i next →
      bound.all (fun b => decide (c.regs i < b)) = true) :
    Language.step (runtime bound) (Language.erase (compileWith g h)) turn (encode c) () =
      match c.pc with
      | some pc => match g pc with
        | .halt => Language.dispatch (runtime bound) turn 0 pc.val (encodeRegs c.regs) () h
        | _ => some (encode (tick g c), ())
      | none => some (encode (tick g c), ()) := by
  cases hp : c.pc with
  | none => simp [encode, tick, hp, Language.step]
  | some pc =>
    cases ins : g pc with
    | halt => simp [encode, hp, Language.step, fetch_at, ins, emit]
    | inc i next =>
      simp [encode, hp, Language.step, fetch_at, ins, emit, Language.dispatch, runtime,
        invoke_push (room pc i next hp ins), Language.pick, tick]
    | dec i z pos =>
      cases v : c.regs i with
      | zero =>
        simp [encode, hp, Language.step, fetch_at, ins, emit, Language.dispatch, runtime,
          invoke_pop_zero v, Language.pick, tick, v]
      | succ v' =>
        simp [encode, hp, Language.step, fetch_at, ins, emit, Language.dispatch, runtime,
          invoke_pop_succ v, Language.pick, tick, v]

private theorem tick_if_room (g : Graph r n) (c : Config r n) (bound : Option Nat)
    (turn : Language.Turn Unit) (room : ∀ pc i next, c.pc = some pc → g pc = .inc i next →
      bound.all (fun b => decide (c.regs i < b)) = true) :
    Language.step (runtime bound) (Language.erase (compile g)) turn (encode c) () =
      some (encode (tick g c), ()) := by
  rw [compile, compiled_step g c _ bound turn room]
  cases h : c.pc with
  | none => rfl
  | some pc => cases ins : g pc <;> simp [Language.dispatch, tick, encode, h, ins]

theorem tick_compiles (g : Graph r n) (c : Config r n) (bound : Option Nat)
    (turn : Language.Turn Unit) (room : ∀ i, bound.all (fun b => decide (c.regs i < b)) = true) :
    Language.step (runtime bound) (Language.erase (compile g)) turn (encode c) () =
      some (encode (tick g c), ()) :=
  tick_if_room g c bound turn (fun _ i _ _ _ => room i)

/-- Full counters may still be decremented or inspected. Only a push whose
    new value exceeds the capacity changes the compiled control path. -/
theorem tick_fits (g : Graph r n) (c : Config r n) (cap : Nat) (turn : Language.Turn Unit)
    (room : ∀ i, (tick g c).regs i ≤ cap) :
    Language.step (runtime (some cap)) (Language.erase (compile g)) turn (encode c) () =
      some (encode (tick g c), ()) := by
  apply tick_if_room
  intro pc i next here ins
  have bound := room i
  simpa [tick, here, ins, put] using bound

/-- Every finite prefix on unrestricted storage corresponds exactly to the
same number of source steps under *any* schedule. -/
theorem ideal_trace (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit)) :
    Language.run (runtime none) (Language.erase (compile g)) (encode c) () turns =
      some (encode (after g c turns.length), ()) := by
  induction turns generalizing c with
  | nil => rfl
  | cons e es ih =>
    simp only [Language.run, tick_compiles g c none e (fun _ => rfl), Option.bind_some,
      List.length_cons, after]
    exact ih (tick g c)

theorem encode_injective_state {c d : Config r n} (eq : encode c = encode d) : c = d := by
  obtain ⟨cp, cr⟩ := c
  obtain ⟨dp, dr⟩ := d
  cases cp <;> cases dp <;> simp_all [encode, Fin.ext_iff] <;>
    first | exact encode_injective eq | exact encode_injective eq.2

/-- Reflection includes registers as well as the program counter. -/
theorem trace_iff (g : Graph r n) (c d : Config r n) (turns : List (Language.Turn Unit)) :
    Language.run (runtime none) (Language.erase (compile g)) (encode c) () turns = some (encode d, ()) ↔
      after g c turns.length = d := by
  rw [ideal_trace]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  exact ⟨encode_injective_state, congrArg encode⟩

/-- The capacity need only fit the actual values reached in the prefix. -/
theorem bounded_exact (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit))
    (bound : Nat) (fit : PrefixFits g c turns.length bound) :
    Language.run (runtime (some bound)) (Language.erase (compile g)) (encode c) () turns =
      some (encode (after g c turns.length), ()) := by
  induction turns generalizing c with
  | nil => rfl
  | cons e es ih =>
    have next (i : Fin r) : (tick g c).regs i ≤ bound := fit 1 (by simp) i
    rw [Language.run, tick_fits g c bound e next]
    apply ih
    intro k hk i
    exact fit (k+1) (by simpa using hk) i

/-- One step can consume at most one new cell. -/
theorem bounded_trace (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit))
    (bound : Nat) (room : ∀ i, c.regs i + turns.length ≤ bound) :
    Language.run (runtime (some bound)) (Language.erase (compile g)) (encode c) () turns =
      some (encode (after g c turns.length), ()) :=
  bounded_exact g c turns bound (fits_of_room g c turns.length bound room)

/-- For any finite input and horizon we can compute a finite capacity that
suffices. This is a per-stack cell count. Native node allocation and memory
layout remain implementation obligations. -/
theorem finite_workspace (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit)) :
    ∃ bound, Language.run (runtime (some bound)) (Language.erase (compile g)) (encode c) () turns =
      some (encode (after g c turns.length), ()) := by
  refine ⟨(List.ofFn c.regs).max?.getD 0 + turns.length, bounded_trace g c turns _ ?_⟩
  intro i
  exact Nat.add_le_add_right (List.le_max?_getD_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)) _

/-- A failed allocation reaches the checked failure exit on the next step,
retaining all values that existed before the attempted push. -/
theorem full_push_returns_failure (g : Graph r n) (pc : Fin n) (rs : Regs r)
    (op : g pc = .inc i next) (full : cap ≤ rs i) (attempt finish : Language.Turn Unit) :
    Language.run (runtime (some cap)) (Language.erase (compile g)) (encode ⟨some pc, rs⟩) ()
        [attempt, finish] = some (.returned false (encodeRegs rs), ()) := by
  have noRoom : ¬rs i < cap := by omega
  simp [compile, encode, Language.run, Language.step, fetch_at, fetch_oom, op, emit,
    Language.dispatch, runtime, invoke, noRoom, Language.pick]

def badHalt (r n : Nat) : Instruction r := .prim (.peek r) n n

private theorem bad_step_with (g : Graph r n) (c : Config r n) (bound : Option Nat)
    (turn : Language.Turn Unit) (live : c.pc ≠ none)
    (room : ∀ i, bound.all (fun b => decide (c.regs i < b)) = true) :
    Language.step (runtime bound) (Language.erase (compileWith g (badHalt r n))) turn (encode c) () =
      if (tick g c).pc = none then none else some (encode (tick g c), ()) := by
  rw [compiled_step g c _ bound turn (fun _ i _ _ _ => room i)]
  cases hp : c.pc with
  | none => contradiction
  | some pc =>
    cases ins : g pc with
    | halt => simp [tick, hp, ins, badHalt, Language.dispatch, runtime, invoke]
    | inc i next => simp [tick, hp, ins]
    | dec i z next => cases h : c.regs i <;> simp [tick, hp, ins, h]

theorem bad_step (g : Graph r n) (c : Config r n) (turn : Language.Turn Unit)
    (live : c.pc ≠ none) :
    Language.step (runtime none) (Language.erase (compileWith g (badHalt r n))) turn (encode c) () =
      if (tick g c).pc = none then none else some (encode (tick g c), ()) :=
  bad_step_with g c none turn live (fun _ => rfl)

theorem bad_step_room (g : Graph r n) (c : Config r n) (cap : Nat) (turn : Language.Turn Unit)
    (live : c.pc ≠ none) (room : ∀ i, c.regs i < cap) :
    Language.step (runtime (some cap)) (Language.erase (compileWith g (badHalt r n))) turn (encode c) () =
      if (tick g c).pc = none then none else some (encode (tick g c), ()) :=
  bad_step_with g c (some cap) turn live (by simpa using room)

theorem bad_step_or_oom (g : Graph r n) (c : Config r n) (cap : Nat) (turn : Language.Turn Unit) :
    let image := Language.erase (compileWith g (badHalt r n))
    let limited := Language.step (runtime (some cap)) image turn (encode c) ()
    limited = Language.step (runtime none) image turn (encode c) () ∨
      limited = some (.active 0 n (encodeRegs c.regs), ()) := by
  dsimp only
  cases hp : c.pc with
  | none => exact Or.inl (by simp [encode, hp, Language.step])
  | some pc =>
    cases ins : g pc with
    | inc i next =>
      by_cases room : c.regs i < cap
      · left
        simp [encode, hp, Language.step, fetch_at, emit, ins, Language.dispatch, runtime, invoke, room]
      · right
        simp [encode, hp, Language.step, fetch_at, emit, ins, Language.dispatch, runtime, invoke, room,
          Language.pick]
    | dec i z next =>
      left
      simp [encode, hp, Language.step, fetch_at, emit, ins, Language.dispatch, runtime, invoke]
    | halt =>
      left
      simp [encode, hp, Language.step, fetch_at, emit, ins, Language.dispatch, runtime, invoke, badHalt]

theorem bad_oom_step (g : Graph r n) (cap : Nat) (turn : Language.Turn Unit) (xs : Stacks r) :
    Language.step (runtime (some cap)) (Language.erase (compileWith g (badHalt r n))) turn
        (.active 0 n xs) () = some (.returned false xs, ()) := by
  simp [Language.step, fetch_oom, Language.dispatch]

namespace Example

/-- The actual checker admits the arbitrary-input addition program. Its output
stack lengths are 0 and x+y, including when x=0. -/
theorem addition_source (x y : Nat) (turns : List (Language.Turn Unit)) (len : turns.length = 2*x+2) :
    Language.run (runtime none) (Language.erase (compile addition)) (encode (start x y)) () turns =
      some (.returned true (encodeRegs (pair 0 (x+y))), ()) := by
  rw [ideal_trace, len, addition_result]
  rfl

example : Language.check (rules 2) (compile addition) = true := by decide

end Example
end Colang.Universality
