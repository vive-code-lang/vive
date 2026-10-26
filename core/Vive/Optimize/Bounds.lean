import Vive.LowLevel
import Vive.Optimize.Flow

namespace Vive.Optimize.Bounds

open System

deriving instance DecidableEq for Arg

def InBounds (x : State) (slot : Nat) (idx : Arg) : Prop :=
  ∃ row epoch cells v, x[slot]? = some row ∧ row.val = .owner epoch cells ∧
    idx.eval x = some v ∧ v.toNat < cells.size

def LengthIs (x : State) (slot length : Nat) : Prop :=
  ∃ row epoch cells, x[slot]? = some row ∧ row.val = .owner epoch cells ∧ cells.size = length

theorem length_inBounds_lit (extent : LengthIs x s n) (bound : i.toNat < n) :
    InBounds x s (.lit i) := by
  obtain ⟨row, epoch, cells, atSlot, owner, len⟩ := extent
  exact ⟨row, epoch, cells, i, atSlot, owner, rfl, len ▸ bound⟩

theorem load_success_bound {dst s : Nat} {idx : Arg}
    (step : exec (.load dst s idx) x env = some (true, y)) : InBounds x s idx := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some v' =>
    cases row : x[s]? with
    | none => simp [exec, v, row] at step
    | some r =>
      cases val : r.val with
      | vacant | word _ => simp [exec, v, row, val, Val.kind] at step
      | owner epoch cells =>
        by_cases bound : v'.toNat < cells.size
        · exact ⟨r, epoch, cells, v', row, val, v, bound⟩
        · simp [exec, v, row, val, Val.kind, Row.read?, Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at step

theorem store_success_bound {s : Nat} {idx value : Arg}
    (step : exec (.store s idx value) x env = some (true, y)) : InBounds x s idx := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some v' =>
    cases w : value.eval x with
    | none => simp [exec, v, w] at step
    | some w' =>
      cases row : x[s]? with
      | none => simp [exec, v, w, row] at step
      | some r =>
        cases val : r.val with
        | vacant | word _ => simp [exec, v, w, row, val, Val.kind] at step
        | owner epoch cells =>
          by_cases bound : v'.toNat < cells.size
          · exact ⟨r, epoch, cells, v', row, val, v, bound⟩
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step

theorem inBounds_load {dst : Nat} (safe : InBounds x s i) :
    ∃ y, exec (.load dst s i) x env = some (true, y) := by
  obtain ⟨r,e,c,v,atSlot,owner,index,bound⟩ := safe
  exact ⟨putWord x dst c[v.toNat], by simp [exec, index, atSlot, owner, Val.kind, Row.read?, Array.getElem?_eq_getElem bound]⟩

theorem inBounds_store (safe : InBounds x s i) (operand : a.eval x = some v) :
    ∃ y, exec (.store s i a) x env = some (true, y) := by
  obtain ⟨r,e,c,i',atSlot,owner,index,bound⟩ := safe
  exact ⟨x.set s {r with val := .owner e (c.setIfInBounds i'.toNat v)}, by simp [exec, index, operand, atSlot, owner, Val.kind, Row.write?, bound]⟩

theorem allocate_success_length (step : exec (.allocate s (.lit n)) x env = some (true, y)) :
    LengthIs y s n.toNat := by
  cases row : x[s]? with
  | none => simp [exec, Arg.eval, row] at step
  | some r =>
    cases env with
    | false => simp [exec, Arg.eval, row] at step
    | true =>
      simp [exec, Arg.eval, row, Row.alloc?] at step
      obtain rfl := step
      refine ⟨{r with next := r.next+1, val := .owner r.next (Array.replicate n.toNat 0)}, r.next, _, ?_, rfl, Array.size_replicate ..⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).choose


private theorem set_owner_keeps_facts {dst : Nat} {old out : Row} {before after : Array Word}
    (hit : x[dst]? = some old) (oldOwner : old.val = .owner e before)
    (newOwner : out.val = .owner e after) (len : after.size = before.size) :
    (∀ {s i}, InBounds x s i → InBounds (x.set dst out) s i) ∧
    (∀ {s n}, LengthIs x s n → LengthIs (x.set dst out) s n) := by
  have atDst := List.getElem?_eq_some_iff.mp hit
  have eval : ∀ a : Arg, a.eval (x.set dst out) = a.eval x := by
    intro a
    cases a with
    | lit => rfl
    | reg j =>
      by_cases same : dst = j
      · subst j
        simp [Arg.eval, getWord?, List.getElem?_set_self atDst.choose, hit, oldOwner, newOwner]
      · simp [Arg.eval, getWord?, List.getElem?_set_ne same]
  have extent : ∀ {s n}, LengthIs x s n → LengthIs (x.set dst out) s n := by
    rintro s n ⟨row, epoch, cells, found, owner, size⟩
    by_cases same : dst = s
    · subst s
      cases Option.some.inj (hit.symm.trans found)
      cases oldOwner.symm.trans owner
      exact ⟨out, e, after, List.getElem?_set_self atDst.choose, newOwner, len.trans size⟩
    · exact ⟨row, epoch, cells, (List.getElem?_set_ne same).trans found, owner, size⟩
  refine ⟨?_, extent⟩
  rintro s i ⟨row, epoch, cells, v, found, owner, value, bound⟩
  obtain ⟨row', epoch', cells', found', owner', same⟩ :=
    extent (s := s) (n := cells.size) ⟨row, epoch, cells, found, owner, rfl⟩
  exact ⟨row', epoch', cells', v, found', owner', (eval i).trans value, same ▸ bound⟩

/-- A store changes contents only; even facts about the destination's length
and bounds survive on either return edge. -/
theorem store_keeps_facts {s : Nat} {idx value : Arg}
    (step : exec (.store s idx value) x env = some (b, y)) :
    (∀ {slot i}, InBounds x slot i → InBounds y slot i) ∧
    (∀ {slot n}, LengthIs x slot n → LengthIs y slot n) := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some index =>
    cases w : value.eval x with
    | none => simp [exec, v, w] at step
    | some word =>
      cases row : x[s]? with
      | none => simp [exec, v, w, row] at step
      | some r =>
        cases val : r.val with
        | vacant | word _ => simp [exec, v, w, row, val, Val.kind] at step
        | owner epoch cells =>
          by_cases bound : index.toNat < cells.size
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step
            obtain ⟨rfl,rfl⟩ := step
            exact set_owner_keeps_facts row val rfl Array.size_setIfInBounds
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step
            obtain ⟨rfl,rfl⟩ := step
            exact ⟨fun h => h, fun h => h⟩

theorem store_success_next_bound (step : exec (.store s idx value) x env = some (true, y)) :
    InBounds y s idx := (store_keeps_facts step).1 (store_success_bound step)

inductive Fact where
  | access (owner : Nat) (index : Arg)
  | length (owner size : Nat)
  deriving DecidableEq, Repr

abbrev Facts := List Fact

def Fact.holds (x : State) : Fact → Prop
  | .access s i => InBounds x s i
  | .length s n => LengthIs x s n

def Holds (facts : Facts) (x : State) : Prop := ∀ f ∈ facts, f.holds x

/-- Only identical facts on every incoming edge survive a CFG join. -/
def join (a b : Facts) : Facts := a.filter (b.contains ·)

theorem join_left (valid : Holds a x) : Holds (join a b) x :=
  fun f member => valid f (List.mem_filter.mp member).1

theorem join_right (valid : Holds b x) : Holds (join a b) x :=
  fun f member => valid f (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private def implies (slot : Nat) (index : Arg) : Fact → Bool
  | .access s i => decide (s = slot ∧ i = index)
  | .length s n => match index with
    | .lit i => decide (s = slot ∧ i.toNat < n)
    | .reg _ => false

def proves (facts : Facts) (slot : Nat) (index : Arg) := facts.any (implies slot index)

theorem proves_inBounds (admitted : proves facts s i = true) (valid : Holds facts x) : InBounds x s i := by
  obtain ⟨f, hf, hit⟩ := List.any_eq_true.mp admitted
  have holds := valid f hf
  cases f with
  | access slot idx =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact holds
  | length slot len =>
    cases i with
    | reg => contradiction
    | lit w =>
      obtain ⟨rfl,bound⟩ := of_decide_eq_true hit
      exact length_inBounds_lit holds bound

private def depends (f : Fact) (dst : Nat) : Bool :=
  match f with
  | .access s (.reg i) => s == dst || i == dst
  | .access s _ | .length s _ => s == dst

private def forget (dst : Nat) (facts : Facts) := facts.filter (!depends · dst)

private theorem forget_sound (valid : Holds facts x)
    (unchanged : ∀ j, j ≠ dst → y[j]? = x[j]?) : Holds (forget dst facts) y := by
  intro f member
  obtain ⟨mem, keep⟩ := List.mem_filter.mp member
  have holds := valid f mem
  cases f with
  | length s n =>
    have other : s ≠ dst := by simpa [depends] using keep
    obtain ⟨row,e,cells,hit,owner,size⟩ := holds
    exact ⟨row,e,cells,(unchanged _ other).trans hit,owner,size⟩
  | access s idx =>
    obtain ⟨row,e,cells,v,hit,owner,value,bound⟩ := holds
    have other : s ≠ dst := by
      intro same; subst s; cases idx <;> simp [depends] at keep
    refine ⟨row,e,cells,v,(unchanged _ other).trans hit,owner,?_,bound⟩
    cases idx with
    | lit => exact value
    | reg i =>
      have separate : i ≠ dst := by simpa [depends, other] using keep
      simpa [Arg.eval, getWord?, unchanged _ separate] using value

private theorem insert_sound (valid : Holds facts x) (new : f.holds x) : Holds (facts.insert f) x :=
  fun g hg => (List.mem_insert_iff.mp hg).elim (fun eq => eq ▸ new) (valid g)

/-- A load supplies a fact about the input registers. Forget the destination
after adding it, including when the load replaces its own index. -/
private def afterRead (op : Op) (facts : Facts) : Facts :=
  match op with
  | .load _ s i => facts.insert (.access s i)
  | _ => facts

private theorem afterRead_sound (valid : Holds facts x) (step : exec op x env = some (true, y)) :
    Holds (afterRead op facts) x := by
  cases op <;> first | exact valid | exact insert_sound valid (load_success_bound step)

/-- Only the success edge of allocation establishes extent. The failed
allocation keeps the previous state. -/
private def afterAlloc (op : Op) (facts : Facts) : Facts :=
  match op with
  | .allocate s (.lit n) => facts.insert (.length s n.toNat)
  | _ => facts

private theorem afterAlloc_sound (valid : Holds facts y) (step : exec op x env = some (true, y)) :
    Holds (afterAlloc op facts) y := by
  cases op <;> try exact valid
  case allocate _ length =>
    cases length <;> first | exact valid | exact insert_sound valid (allocate_success_length step)

def writeSlot? : Op → Option Nat
  | .set d _ | .ctz d _ | .bin _ d _ _ | .load d _ _ | .allocate d _
  | .grow d _ | .release d | .clear d => some d
  | _ => none

private def WritesOnly (x y : State) (dst : Nat) (b : Bool) : Prop :=
  (∀ j, j ≠ dst → y[j]? = x[j]?) ∧ (b = false → y = x)

private theorem writes_set (x : State) (d : Nat) (r : Row) : WritesOnly x (x.set d r) d true :=
  ⟨fun _ other => List.getElem?_set_ne other.symm, by simp⟩

private theorem writes_word (x : State) (d : Nat) (v : Word) : WritesOnly x (putWord x d v) d true :=
  ⟨fun _ other => List.getElem?_modify_ne _ _ other.symm, by simp⟩

private theorem writes_none (x : State) (d : Nat) : WritesOnly x x d false :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem write_slot_effect (classified : writeSlot? op = some dst)
    (step : exec op x env = some (b,y)) :
    (∀ j, j ≠ dst → y[j]? = x[j]?) ∧ (b = false → y = x) := by
  change WritesOnly x y dst b
  cases op <;> cases classified <;>
    simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq, Prod.mk.injEq] at step
  case set | ctz => obtain ⟨_,_,_,_,rfl,rfl⟩ := step; exact writes_word ..
  case bin => obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := step; exact writes_word ..
  case clear => obtain ⟨_,_,rfl,rfl⟩ := step; exact writes_set ..
  case release => obtain ⟨_,_,_,_,rfl,rfl⟩ := step; exact writes_set ..
  case allocate =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · obtain ⟨_,_,rfl,rfl⟩ := step; exact writes_set ..
    · obtain ⟨rfl,rfl⟩ := step; exact writes_none ..
  case grow =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · contradiction
    · split at step
      · obtain ⟨out, _, result⟩ := Option.bind_eq_some.mp step
        cases Option.some.inj result
        exact writes_set ..
      · obtain ⟨rfl,rfl⟩ := step; exact writes_none ..
  case load =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · contradiction
    · split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact writes_word ..
      · exact writes_none ..

/-- Read and write effects apply to individual outgoing edges. Any other
operation is a barrier until its effect on slots has been established. -/
def transferOp (op : Op) (facts : Facts) (ok : Bool) : Facts :=
  match writeSlot? op with
  | some dst =>
    if ok then afterAlloc op (forget dst (afterRead op facts)) else facts
  | none => match op with
    | .test .. => facts
    | .store s i _ => if ok then facts.insert (.access s i) else facts
    | _ => []

theorem transferOp_sound (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (transferOp op facts b) y := by
  unfold transferOp
  cases written : writeSlot? op with
  | some dst =>
    have effect := write_slot_effect written step
    cases b with
    | false => exact effect.2 rfl ▸ valid
    | true => exact afterAlloc_sound (forget_sound (afterRead_sound valid step) effect.1) step
  | none =>
    have none : Holds [] y := fun _ h => by cases h
    cases op <;> try exact none
    case test c a b =>
      simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
        Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨_,_,_,_, _, rfl⟩ := step
      exact valid
    case store s i value =>
      have kept := store_keeps_facts step
      have old : Holds facts y := by
        intro f member
        cases f with
        | length slot n => exact kept.2 (valid (.length slot n) member)
        | access slot j => exact kept.1 (valid (.access slot j) member)
      cases b with
      | true => exact insert_sound old (store_success_next_bound step)
      | false => exact old

open Language
private abbrev Block := Standard.Ctx × Instr Standard.Op Standard.Cut

inductive Effect where
  | unchanged
  | system (op : Op) (ok : Bool)
  | unknown

private def Effect.transfer : Effect → Facts → Facts
  | .unchanged, f => f
  | .system op b, f => transferOp op f b
  | .unknown, _ => []

/-- Calls, forks and linked primitives may arbitrarily change the local state.
The checked primitive rules identify feasible outcomes of each System block. -/
def Effect.permits : Effect → State → State → Prop
  | .unchanged, x, y => y = x
  | .system op b, x, y => ∃ env, exec op x env = some (b, y)
  | .unknown, _, _ => True

private theorem Effect.sound (effect : Effect) (valid : Holds facts x) (taken : effect.permits x y) :
    Holds (effect.transfer facts) y := by
  cases effect with
  | unchanged => exact taken ▸ valid
  | system op b => obtain ⟨env,step⟩ := taken; exact transferOp_sound valid step
  | unknown => exact fun _ member => by cases member

private def outgoing (block : Block) : List (Nat × Effect) :=
  match block.2 with
  | .jump target => [(target, .unchanged)]
  | .branch yes no => [(yes, .unchanged), (no, .unchanged)]
  | .prim (.inl (.system op)) yes no =>
    match checkOp op block.1.1.1 with
    | some arms =>
      ((arms.1.map fun _ => (yes, .system op true)).toList ++
       (arms.2.map fun _ => (no, .system op false)).toList)
    | none => []
  | .prim _ yes no | .call _ _ yes no | .fork _ _ _ yes no => [(yes, .unknown), (no, .unknown)]
  | .tail _ | .ret _ => []

abbrev Graph := Array (List (Nat × Effect))

def graph (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Graph := f.blocks.toArray.map outgoing

private theorem system_outcome (ctx : Standard.Ctx) (checked : checkOp op ctx.1.1 = some arms)
    (rep : Rep territory ctx.1.1 x) (ran : exec op x env = some (b, y)) :
    (pick (yes,no) b, Effect.system op b) ∈ outgoing (ctx, .prim (.inl (.system op)) yes no) := by
  obtain ⟨b',y',u,raw,arm,_⟩ := primitive_sound rep op env checked
  cases Option.some.inj (ran.symm.trans raw)
  cases b <;> simp [pick] at arm <;> simp [outgoing, checked, arm, pick]

private def transfer (graph : Graph) (pc : Nat) (facts : Facts) : List (Nat × Facts) :=
  (graph[pc]?.getD []).map fun (dst, effect) => (dst, effect.transfer facts)

def Step (graph : Graph) (pc : Nat) (x : State) (dst : Nat) (y : State) : Prop :=
  ∃ effect, (dst, effect) ∈ graph[pc]?.getD [] ∧ effect.permits x y

/-- A raw execution from a represented block state follows an edge in the
analysis, even when the same label receives success and failure outcomes. -/
theorem system_step {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system op)) yes no))
    (checked : checkOp op ctx.1.1 = some arms) (rep : Rep territory ctx.1.1 x)
    (ran : exec op x env = some (b, y)) : Step (graph f) pc x (pick (yes,no) b) y := by
  refine ⟨.system op b, ?_, env, ran⟩
  simpa [graph, Array.getElem?_map, atPC] using system_outcome ctx checked rep ran (yes := yes) (no := no)

def solve (graph : Graph) := forward graph.size ([] : Facts) join (transfer graph)

/-- Every reachable guard admitted by the fixed point is in bounds, including
on every trip around a loop and after every possible call result. -/
theorem inBounds_on_visit {graph : Graph} (solved : solve graph = some a) (trace : Visit (Step graph) startState pc x)
    (atBlock : (a[pc]?).join = some facts) (admitted : proves facts s i = true) :
    InBounds x s i := by
  have initialOK : Holds [] startState := fun _ h => by cases h
  obtain ⟨found, atPC, valid⟩ := facts_on_visit solved initialOK
    (fun equal valid => beq_iff_eq.mp equal ▸ join_right valid)
    (fun {pc old x dst y} valid ⟨effect, mem, taken⟩ =>
      ⟨effect.transfer old, List.mem_map.mpr ⟨(dst,effect), mem, rfl⟩, effect.sound valid taken⟩)
    trace
  obtain rfl := Option.some.inj (atPC.symm.trans atBlock)
  exact proves_inBounds admitted valid

def access : Instr Standard.Op Standard.Cut → Option (Nat × Arg)
  | .prim (.inl (.system (.load _ s i))) .. | .prim (.inl (.system (.store s i _))) .. => some (s, i)
  | _ => none

/-- True at exactly the labels where this analysis proves the access guard
redundant. A missing solution retains every guard in the procedure. -/
def analyze (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Array Bool :=
  match solve (graph f) with
  | none => Array.replicate f.blocks.length false
  | some solution => f.blocks.toArray.mapIdx fun pc block =>
    (solution[pc]?).join.any fun facts => (access block.2).any fun (s, i) => proves facts s i

/-- The decision consumed by the native renderer implies the concrete bound
on every modeled visit to this exact instruction. -/
theorem analyze_sound {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (trace : Visit (Step (graph f)) startState pc x) (atPC : f.blocks[pc]? = some (ctx, ins))
    (accessed : access ins = some (s,i)) (elided : (analyze f)[pc]? = some true) : InBounds x s i := by
  unfold analyze at elided
  cases solved : solve (graph f) with
  | none => simp [solved, Array.getElem?_replicate] at elided
  | some table =>
    simp only [solved, Array.getElem?_mapIdx, List.getElem?_toArray, atPC, Option.map_some,
      Option.some.injEq] at elided
    have elided : (table[pc]?).join.any (fun facts => (access ins).any fun (s, i) => proves facts s i) = true :=
      Option.some.inj elided
    rw [accessed] at elided
    cases atBlock : (table[pc]?).join with
    | none => rw [atBlock] at elided; contradiction
    | some facts => exact inBounds_on_visit solved trace atBlock (by rwa [atBlock] at elided)

end Vive.Optimize.Bounds


