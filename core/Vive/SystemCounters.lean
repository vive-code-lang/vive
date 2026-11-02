import Vive.CounterWords
import Vive.System

/-! Counter machines in the same systems library as the recursive graph programs.
    Each counter is a stack of zero words in a row. A conditional decrement
    restores into that row's word slot, whose value therefore stays zero. -/
namespace Vive.Universality.SystemCounters

abbrev Proc := Language.Proc System.Ctx System.Op System.Cut
abbrev Program := Language.Program System.Ctx System.Op System.Cut
abbrev State := Language.Machine System.State System.Cut

def ctx (r : Nat) : System.Ctx := List.replicate r .word

private def row (i value : Nat) : System.Row := ⟨i, 0, .word 0, [], List.replicate value 0⟩

def rows (rs : Regs r) : System.State := List.ofFn (fun i => row i.val (rs i))

@[simp] private theorem slot (rs : Regs r) (i : Fin r) : (rows rs)[i.val]? = some (row i (rs i)) := by
  simp [rows, List.getElem?_ofFn, i.isLt]

theorem rows_rep (rs : Regs r) : System.Rep (List.range r) (ctx r) (rows rs) := by
  have names : System.banks (rows rs) = List.range r := by
    apply List.ext_getElem?
    intro j
    by_cases h : j < r
    · simp [System.banks, rows, List.getElem?_ofFn, h, row, List.getElem?_range h]
    · simp [System.banks, rows, List.getElem?_ofFn, h, getElem?_neg (List.range r) j (by simpa using h)]
  refine ⟨?_, names ▸ List.Perm.refl _, List.nodup_range, ?_⟩
  · apply List.ext_getElem?
    intro j
    by_cases h : j < r <;> simp [System.shape, rows, ctx, row, System.Val.kind, List.getElem?_ofFn,
      List.getElem?_replicate, h, Function.comp_def]
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    simp [System.Accounted, row, System.Val.liveEpochs]

private theorem rows_injective {rs ss : Regs r} (eq : rows rs = rows ss) : rs = ss := by
  funext i
  have h := congrArg (fun xs : System.State => xs[i.val]?.map fun v => v.saved.length) eq
  simpa [row] using h

private theorem set_row (rs : Regs r) (i : Fin r) (v : Nat) :
    (rows rs).set i.val (row i v) = rows (put rs i v) := by
  apply List.ext_getElem?
  intro j
  by_cases e : i.val = j
  · subst j
    simp [rows, put, List.getElem?_ofFn, i.isLt]
  · rw [List.getElem?_set_ne e]
    by_cases range : j < r
    · have ne : (⟨j,range⟩ : Fin r) ≠ i := fun h => e (congrArg Fin.val h).symm
      simp [rows, List.getElem?_ofFn, range, put, ne]
    · simp [rows, List.getElem?_ofFn, range]

private theorem put_zero (rs : Regs r) (i : Fin r) : System.putWord (rows rs) i 0 = rows rs := by
  rw [System.putWord, System.modify_eq_set_of_slot (slot rs i)]
  change (rows rs).set i.val (row i (rs i)) = rows rs
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp (slot rs i)
  rw [← same, List.set_getElem_self inside]

private theorem save (rs : Regs r) (i : Fin r) (env : Bool) :
    System.exec (.save i (.lit 0)) (rows rs) env = some (true, rows (put rs i (rs i + 1))) := by
  have push : (row i (rs i)).save 0 = row i (rs i + 1) := by simp [row, System.Row.save, List.replicate_succ]
  simp [System.exec, Vive.Core.IR.Arg.eval, push, set_row]

private theorem restore_zero (rs : Regs r) (i : Fin r) (h : rs i = 0) (env : Bool) :
    System.exec (.restore i i) (rows rs) env = some (false, rows rs) := by
  simp [System.exec, System.Row.restore?, row, h]

private theorem restore_succ (rs : Regs r) (i : Fin r) (h : rs i = v + 1) (env : Bool) :
    System.exec (.restore i i) (rows rs) env = some (true, rows (put rs i v)) := by
  have pop : (row i (rs i)).restore? = some (0, row i v) := by simp [row, System.Row.restore?, h, List.replicate_succ]
  simp [System.exec, pop, set_row, put_zero]

def emit : Instr r n → Language.Instr System.Op System.Cut
  | .inc i next => .prim (.save i (.lit 0)) next.val n
  | .dec i zero pos => .prim (.restore i i) pos.val zero.val
  | .halt => .ret true

def proc (g : Graph r n) : Proc :=
  ⟨ctx r, (ctx r, ctx r), List.ofFn (fun pc => (ctx r, emit (g pc))) ++ [(ctx r, .ret false)]⟩

def compile (g : Graph r n) : Program := [proc g]

def encode (c : Config r n) : State := match c.pc with
  | none => .returned true (rows c.regs)
  | some pc => .active 0 pc.val (rows c.regs)

private theorem block_at (g : Graph r n) (pc : Fin n) :
    (proc g).blocks[pc.val]? = some (ctx r, emit (g pc)) := by
  change (List.ofFn _ ++ _)[pc.val]? = _
  rw [List.getElem?_append_left (by simp [pc.isLt])]
  simp [List.getElem?_ofFn, pc.isLt]

private theorem last_block (g : Graph r n) : (proc g).blocks[n]? = some (ctx r, .ret false) := by
  change (List.ofFn _ ++ _)[n]? = _
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem edge (g : Graph r n) (k : Nat) (inside : k ≤ n) :
    Language.edge System.rules (proc g) (ctx r) k = true := by
  rcases Nat.lt_or_eq_of_le inside with lt | rfl
  · simp [Language.edge, block_at g ⟨k,lt⟩, System.rules]
  · simp [Language.edge, last_block, System.rules]

private theorem set_kind (i : Fin r) : (ctx r).set i.val .word = ctx r := by
  have slot : (ctx r)[i.val]? = some .word := by simp [ctx, i.isLt]
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp slot
  rw [← same, List.set_getElem_self inside]

theorem compile_accepted (g : Graph r n) : Language.check System.rules (compile g) = true := by
  simp only [compile, Language.check, List.all_cons, List.all_nil, Bool.and_true,
    show (proc g).entry = ctx r from rfl, edge g 0 (Nat.zero_le _),
    Bool.true_and, List.all_eq_true]
  intro block member
  rcases List.mem_append.mp member with main | last_
  · obtain ⟨pc, rfl⟩ := List.mem_ofFn.mp main
    cases ins : g pc with
    | halt => simp [emit, ins, Language.checkBlock, System.rules, proc, Language.pick]
    | inc i next =>
      have slot : (ctx r)[i.val]? = some .word := by simp [ctx, i.isLt]
      simp [emit, ins, Language.checkBlock, System.rules, System.checkOp, System.present, Vive.Core.IR.Arg.typed,
        slot, Language.both, Language.pick]
      exact edge _ _ (Nat.le_of_lt next.isLt)
    | dec i zero pos =>
      have slot : (ctx r)[i.val]? = some .word := by simp [ctx, i.isLt]
      simp [emit, ins, Language.checkBlock, System.rules, System.checkOp, System.writable, System.present,
        slot, set_kind, Language.both, Language.pick]
      exact ⟨edge _ _ (Nat.le_of_lt pos.isLt), edge _ _ (Nat.le_of_lt zero.isLt)⟩
  · have eq : block = (ctx r, .ret false) := by simpa using last_
    subst block; simp [Language.checkBlock, System.rules, proc, Language.pick]

theorem tick_compiles (g : Graph r n) (c : Config r n) (turn : Language.Turn Bool) :
    Language.step System.runtime (Language.erase (compile g)) turn (encode c) () = some (encode (tick g c), ()) := by
  cases hp : c.pc with
  | none => simp [encode, tick, hp, Language.step]
  | some pc =>
    have hit : Language.fetch (Language.erase (compile g)) 0 pc.val = some (emit (g pc)) := by
      simp [Language.fetch, Language.erase, compile, block_at]
    cases ins : g pc with
    | inc i next => simp [encode, tick, hp, ins, Language.step, hit, emit, Language.dispatch, System.runtime, save, Language.pick]
    | halt => simp [encode, tick, hp, ins, Language.step, hit, emit, Language.dispatch]
    | dec i zero pos =>
      cases v : c.regs i with
      | zero => simp [encode, tick, hp, ins, v, Language.step, hit, emit, Language.dispatch,
          System.runtime, restore_zero _ _ v, Language.pick]
      | succ x => simp [encode, tick, hp, ins, v, Language.step, hit, emit, Language.dispatch,
          System.runtime, restore_succ _ _ v, Language.pick]

/-- Every finite prefix stores the complete register values in real System rows. -/
theorem trace (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Bool)) :
    Language.run System.runtime (Language.erase (compile g)) (encode c) () turns =
      some (encode (after g c turns.length), ()) := by
  induction turns generalizing c with
  | nil => rfl
  | cons e es ih =>
    simp only [Language.run, tick_compiles, Option.bind_some, List.length_cons, after]
    exact ih (tick g c)

theorem trace_iff (g : Graph r n) (c d : Config r n) (turns : List (Language.Turn Bool)) :
    Language.run System.runtime (Language.erase (compile g)) (encode c) () turns = some (encode d, ()) ↔
      after g c turns.length = d := by
  rw [trace]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, congrArg encode⟩
  generalize after g c turns.length = e
  obtain ⟨ep,er⟩ := e
  obtain ⟨dp,dr⟩ := d
  cases ep <;> cases dp <;> intro same <;> simp_all [encode, Fin.ext_iff] <;>
    first | exact rows_injective same | exact rows_injective same.2

/-- When the prefix fits in machine words the systems program and its word
    representation reach the same label and all counters agree numerically.
    Each concrete run uses its own operations on its own representation. -/
theorem word_refinement (g : Graph r n) (c : Config r n) (es : List (Language.Turn Bool))
    (cap : UInt64) (fit : PrefixFits g c es.length cap.toNat) :
    ∃ d : Config r n,
      Language.run System.runtime (Language.erase (compile g)) (encode c) () es = some (encode d, ()) ∧
      Language.run (Words.wordRuntime cap) (Language.erase (Universality.compile g))
        (Words.packState (Universality.encode c)) () (es.map fun e => ⟨e.path, e.branch, ()⟩) =
          some (Words.packState (Universality.encode d), ()) ∧
      ∀ i, (Words.pack (encodeRegs d.regs) i).toNat = d.regs i := by
  refine ⟨after g c es.length, trace g c es, ?_, ?_⟩
  · simpa using Words.word_trace_exact g c (es.map fun e => ⟨e.path, e.branch, ()⟩) cap (by simpa using fit)
  · intro i
    have lt := Nat.lt_of_le_of_lt (fit es.length (Nat.le_refl _) i) cap.toNat_lt
    simp [Words.pack, Nat.mod_eq_of_lt lt]

theorem addition (x y : Nat) (turns : List (Language.Turn Bool)) (len : turns.length = 2*x+2) :
    Language.run System.runtime (Language.erase (compile Example.addition)) (encode (Example.start x y)) () turns =
      some (.returned true (rows (Example.pair 0 (x+y))), ()) := by
  rw [trace, len, Example.addition_result]
  rfl

end Vive.Universality.SystemCounters
