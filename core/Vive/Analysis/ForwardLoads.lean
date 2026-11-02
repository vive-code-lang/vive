import Vive.Analysis.Bounds

namespace Vive.Analysis.ForwardLoads

open System Language

/-- The last successful access to this cell supplied a value still available
in a literal or a word slot. Both the index and the value can be clobbered. -/
structure Cell where
  owner : Nat
  index : Arg
  value : Arg
  deriving DecidableEq

abbrev Facts := List Cell

private def join (a b : Facts) : Facts := a.filter (b.contains ·)

private def mentions (dst : Nat) : Arg → Bool
  | .lit _ => false
  | .reg r => r == dst

private def forget (dst : Nat) (facts : Facts) := facts.filter fun f =>
  f.owner != dst && !mentions dst f.index && !mentions dst f.value

private def transferOp (op : Op) (facts : Facts) (ok : Bool) : Facts :=
  match op with
  | .load dst s i =>
    if !ok then facts else
      let kept := forget dst facts
      if s == dst || mentions dst i then kept else kept.insert ⟨s, i, .reg dst⟩
  | .store s i a => if ok then (forget s facts).insert ⟨s, i, a⟩ else facts
  | .test .. => facts
  | _ => match Bounds.writeSlot? op with
    | some dst => if ok then forget dst facts else facts
    | none => []

private def effect : Bounds.Effect → Facts → Facts
  | .unchanged, facts => facts
  | .system op ok, facts => transferOp op facts ok
  | .frame writes _, facts => facts.filter fun c =>
    !writes.contains c.owner && CallEffects.keeps writes c.index && CallEffects.keeps writes c.value
  | .unknown, _ => []

private def transfer (g : Bounds.Graph) (pc : Nat) (facts : Facts) :=
  (g[pc]?.getD []).map fun (dst, e) => (dst, (effect e facts).take factLimit)

def solve (g : Bounds.Graph) := forward g.size ([] : Facts) join (transfer g)

def select (facts : Facts) (available : Arg → Bool) (s : Nat) (i : Arg) : Option Arg :=
  (facts.find? fun f => decide (f.owner = s ∧ f.index = i) && available f.value).map Cell.value

private def replacement (facts : Facts) (block : Standard.Ctx × Instr Standard.Op Standard.Cut) : Option Arg :=
  match block.2 with
  | .prim (.inl (.system (.load _ s i))) .. => select facts (·.typed block.1.1.1) s i
  | _ => none

/-- At most one word per original load PC. An absent or incomplete solution
leaves all loads checked. A call retains cells whose owner, index and value
survive in its caller's frame. Forks and library effects erase all values. -/
def analyze (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Array (Option Arg) :=
  match solve (Bounds.graph f) with
  | none => Array.replicate f.blocks.length none
  | some table => f.blocks.toArray.mapIdx fun pc block =>
    (table[pc]?).join.bind (replacement · block)

/-- An evaluated index and carrier designate a readable cell with that value.
The native decision separately checks the carrier's type at the use site. -/
private def HoldsCell (f : Cell) (x : State) := ∀ index v,
  f.index.eval x = some index → f.value.eval x = some v →
  ∃ row, x[f.owner]? = some row ∧ row.val.kind = .owner ∧ row.read? index.toNat = some v

private def Holds (facts : Facts) (x : State) := ∀ f ∈ facts, HoldsCell f x

private theorem arg_unchanged (separate : mentions dst a = false)
    (stable : ∀ j, j ≠ dst → y[j]? = x[j]?) : a.eval y = a.eval x := by
  cases a with
  | lit => rfl
  | reg j =>
    have ne : j ≠ dst := by simpa [mentions] using separate
    simp [Vive.Core.IR.Arg.eval, getWord?, stable j ne]

private theorem forget_sound (valid : Holds facts x)
    (stable : ∀ j, j ≠ dst → y[j]? = x[j]?) : Holds (forget dst facts) y := by
  intro f member index v hi hv
  obtain ⟨mem, keep⟩ := List.mem_filter.mp member
  have ⟨owner, idx, val⟩ : f.owner ≠ dst ∧ mentions dst f.index = false ∧ mentions dst f.value = false := by
    simpa [and_assoc] using keep
  obtain ⟨r, atSlot, live, read⟩ := valid f mem index v
    ((arg_unchanged idx stable).symm.trans hi) ((arg_unchanged val stable).symm.trans hv)
  exact ⟨r, (stable _ owner).trans atSlot, live, read⟩

private theorem insert_sound (old : Holds facts x) (added : HoldsCell f x) :
    Holds (facts.insert f) x := fun g member =>
  (List.mem_insert_iff.mp member).elim (fun eq => eq ▸ added) (old g)

/-- On a successful load the destination carries the word read, unless writing
it also replaces the owner or its index. A failed load changes no slots. -/
private theorem load_sound (valid : Holds facts x)
    (step : exec (.load dst s i) x env = some (b,y)) : Holds (transferOp (.load dst s i) facts b) y := by
  have changed := Bounds.write_slot_effect (op := .load dst s i) rfl step
  cases b with
  | false => exact changed.2 rfl ▸ valid
  | true =>
    have kept := forget_sound valid changed.1
    change Holds (if s == dst || mentions dst i then forget dst facts else
      (forget dst facts).insert ⟨s, i, .reg dst⟩) y
    split
    · exact kept
    · rename_i independent
      have ⟨separate, idx⟩ : s ≠ dst ∧ mentions dst i = false := by simpa using independent
      apply insert_sound kept
      intro index v hi hv
      have indexBefore := (arg_unchanged idx changed.1).symm.trans hi
      simp only [exec, indexBefore, Option.bind_eq_bind, Option.some_bind, Option.bind_eq_some] at step
      obtain ⟨row, hit, step⟩ := step
      split at step
      · contradiction
      · rename_i live
        have live' : row.val.kind = .owner := by simpa using live
        cases read : row.read? index.toNat with
        | none => simp [read] at step
        | some word =>
          obtain rfl : putWord x dst word = y := by simpa [read] using step
          have result : word = v := by
            cases hitDst : x[dst]? <;> simp_all [Vive.Core.IR.Arg.eval, getWord?, putWord, List.getElem?_modify_eq]
          exact ⟨row, (changed.1 _ separate).trans hit, live', result ▸ read⟩

/-- A successful store installs a readable word in its own row. Other owners
keep their cells, and a refused write leaves the input state unchanged. -/
private theorem store_sound (valid : Holds facts x)
    (step : exec (.store s i a) x env = some (b,y)) : Holds (transferOp (.store s i a) facts b) y := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨offset, hi, word, hv, row, hit, step⟩ := step
  cases owner : row.val with
  | vacant | word _ => simp [owner, Val.kind] at step
  | owner e cells =>
    simp only [owner, Val.kind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
    by_cases bound : offset.toNat < cells.size
    · simp [Row.write?, owner, bound] at step
      obtain ⟨rfl,rfl⟩ := step
      apply insert_sound (forget_sound valid fun _ other => List.getElem?_set_ne other.symm)
      let out := {row with val := Val.owner e (cells.setIfInBounds offset.toNat word)}
      have found : (x.set s out)[s]? = some out := List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose
      have stable : ∀ arg : Arg, arg.eval (x.set s out) = arg.eval x := by
        intro arg
        cases arg with
        | lit => rfl
        | reg j =>
          by_cases same : s = j
          · subst j
            simp [Vive.Core.IR.Arg.eval, getWord?, found, hit, owner, out]
          · simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_ne same]
      intro idx v hidx hval
      obtain rfl := Option.some.inj (((stable i).trans hi).symm.trans hidx)
      obtain rfl := Option.some.inj (((stable a).trans hv).symm.trans hval)
      exact ⟨out, found, rfl, by simp [Row.read?, out, Array.getElem?_setIfInBounds_self, bound]⟩
    · simp [Row.write?, owner, bound] at step
      obtain ⟨rfl,rfl⟩ := step
      exact valid

private theorem other_write_sound (classified : Bounds.writeSlot? op = some dst)
    (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (if b then forget dst facts else facts) y := by
  have changed := Bounds.write_slot_effect classified step
  cases b with
  | false => exact changed.2 rfl ▸ valid
  | true => exact forget_sound valid changed.1

private theorem effect_sound (e : Bounds.Effect) (valid : Holds facts x) (taken : e.permits x y) :
    Holds (effect e facts) y := by
  have empty : Holds [] y := fun _ h => by cases h
  cases e with
  | unchanged => exact taken ▸ valid
  | unknown => exact empty
  | frame writes _ =>
    intro c member index v hi hv
    obtain ⟨mem, keep⟩ := List.mem_filter.mp member
    have ⟨owner, idx, val⟩ : c.owner ∉ writes ∧ CallEffects.keeps writes c.index ∧
        CallEffects.keeps writes c.value := by simpa [and_assoc, List.contains_iff_mem] using keep
    have frame : CallEffects.Preserves writes x y := taken.1
    obtain ⟨row, atSlot, live, read⟩ := valid c mem index v
      ((frame.arg idx).symm.trans hi) ((frame.arg val).symm.trans hv)
    exact ⟨row, (frame.row _ owner).trans atSlot, live, read⟩
  | system op b =>
    obtain ⟨env,step⟩ := taken
    cases op <;> try first
      | exact empty
      | exact load_sound valid step
      | exact store_sound valid step
      | exact other_write_sound rfl valid step
    case test =>
      simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
        Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨_,_,_,_,_,rfl⟩ := step
      exact valid

private theorem typed_arg {a : Arg} (rep : Rep territory ctx x) (typed : a.typed ctx = true) :
    ∃ v, a.eval x = some v := by
  cases a with
  | lit v => exact ⟨v, rfl⟩
  | reg r => exact rep.wordAt (by simpa [Vive.Core.IR.Arg.typed] using typed)

/-- Every replacement at an original load takes its success edge and writes
exactly the selected word, on every represented visit including loop backs. -/
theorem analyze_sound {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (trace : Visit (Bounds.Step (Bounds.graph f)) startState pc x)
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system (.load dst s i))) yes no))
    (rep : Rep territory ctx.1.1 x) (typedIndex : i.typed ctx.1.1 = true)
    (selected : (analyze f)[pc]? = some (some a)) :
    ∃ v, a.eval x = some v ∧ exec (.load dst s i) x env = some (true, putWord x dst v) := by
  unfold analyze at selected
  cases solved : solve (Bounds.graph f) with
  | none => simp [solved, Array.getElem?_replicate] at selected
  | some table =>
    have initial : Holds [] startState := fun _ h => by cases h
    obtain ⟨facts, atBlock, valid⟩ := facts_on_visit solved initial
      (fun eq old => beq_iff_eq.mp eq ▸ (fun f hf => old f
        (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)))
      (fun {pc fs x dst y} valid ⟨e, mem, taken⟩ =>
        ⟨(effect e fs).take factLimit, List.mem_map.mpr ⟨(dst,e), mem, rfl⟩,
          fun f hf => effect_sound e valid taken f (List.mem_of_mem_take hf)⟩) trace
    change (table[pc]?).join = some facts at atBlock
    simp only [solved, Array.getElem?_mapIdx, List.getElem?_toArray, atPC, atBlock] at selected
    have picked : select facts (·.typed ctx.1.1) s i = some a := Option.some.inj selected
    obtain ⟨cell, found, rfl⟩ := Option.map_eq_some'.mp picked
    have eligible := List.find?_some (p := fun f : Cell =>
      decide (f.owner = s ∧ f.index = i) && f.value.typed ctx.1.1) found
    obtain ⟨matchKey, typedVal⟩ := Bool.and_eq_true_iff.mp eligible
    obtain ⟨owner, idx⟩ := of_decide_eq_true matchKey
    obtain ⟨offset, hi⟩ := typed_arg rep typedIndex
    obtain ⟨v, hv⟩ := typed_arg rep typedVal
    obtain ⟨row, hit, live, read⟩ := valid cell (List.mem_of_find?_eq_some found) offset v (idx ▸ hi) hv
    exact ⟨v, hv, by simp [exec, hi, ← owner, hit, live, read]⟩

end Vive.Analysis.ForwardLoads
