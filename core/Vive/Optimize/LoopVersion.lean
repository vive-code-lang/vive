import Vive.Optimize.LoopRegion
import Vive.Optimize.Reach
import Vive.Optimize.Copy
import Vive.Optimize.Descriptors

namespace Vive.Optimize.LoopVersion

open Language System

/-- A hot iteration executes the original comparison and tests the same index
    against each participating owner's current length. -/
structure Guard where
  index : Nat
  limit : Arg
  owners : List Nat

def Guard.typed (g : Guard) (ctx : Ctx) :=
  (IR.Arg.reg g.index).typed ctx && g.limit.typed ctx && g.owners.all (fun s => ctx[s]? == some .owner)

def Guard.passes (g : Guard) (i n : Word) (length : Nat → Nat) :=
  decide (i < n) && g.owners.all (fun s => decide (i.toNat < length s))

def Guard.facts (g : Guard) : Bounds.Facts := g.owners.map fun s => .access s (.reg g.index)

/-- When the cursor is strictly below the stop, the comparison outcome
    depends only on its operation and operand order. -/
def prefixArm (cmp : Cmp) (reversed : Bool) : Bool :=
  match cmp with | .eq => false | .lt | .le => !reversed

def ordered (reversed : Bool) (a b : α) := if reversed then (b,a) else (a,b)

theorem Guard.enter {g : Guard} (cmp : Cmp) (reversed : Bool) (index : (IR.Arg.reg g.index).eval x = some i) (limit : g.limit.eval x = some n)
    (passed : g.passes i n (Cursor.extent x) = true) :
    let args := ordered reversed (.reg g.index) g.limit
    exec (.test cmp args.1 args.2) x env = some (prefixArm cmp reversed,x) ∧ Bounds.Holds g.facts x := by
  obtain ⟨lt,all⟩ := Bool.and_eq_true_iff.mp passed
  have order := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true lt)
  have ne : i ≠ n := fun h => (Nat.ne_of_lt order) (congrArg UInt64.toNat h)
  have weak := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt order)
  have nlt : ¬ n < i := fun h => Nat.lt_asymm order (UInt64.lt_iff_toNat_lt.mp h)
  have nle : ¬ n ≤ i := fun h => Nat.not_le_of_lt order (UInt64.le_iff_toNat_le.mp h)
  refine ⟨?_, ?_⟩
  · cases reversed <;> cases cmp <;> simp [ordered, exec, index, limit, prefixArm, IR.Cmp.eval, lt, weak, ne, Ne.symm ne, nlt, nle]
  · intro f member
    obtain ⟨s,selected,rfl⟩ := List.mem_map.mp member
    apply Cursor.bound_of_value _ index
    simpa [Cursor.Term.val, Cursor.value, index] using of_decide_eq_true (List.all_eq_true.mp all s selected)

/-- The hot test can read these operands even when it hands the current state
    back to the original header without executing a hot instruction. -/
theorem Guard.operands {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x) :
    (∃ i, (IR.Arg.reg g.index).eval x = some i) ∧ (∃ n, g.limit.eval x = some n) ∧
    ∀ s ∈ g.owners, ∃ r e cells, x[s]? = some r ∧ r.val = .owner e cells := by
  obtain ⟨words,owners⟩ := Bool.and_eq_true_iff.mp typed
  obtain ⟨idx,lim⟩ := Bool.and_eq_true_iff.mp words
  refine ⟨typed_arg rep idx, typed_arg rep lim, ?_⟩
  intro s member
  obtain ⟨r, present, kind⟩ := rep.slotAt (beq_iff_eq.mp (List.all_eq_true.mp owners s member))
  cases tag : r.val with
  | vacant | word => simp [tag, Val.kind] at kind
  | owner e cells => exact ⟨r,e,cells,present,tag⟩

/-- Distinct banks and positive owner lengths provide the native adapter's
    separate nonempty allocations. The same owner never supplies this hint. -/
theorem Guard.separate {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x)
    (passed : g.passes i n (Cursor.extent x) = true) (hs : s ∈ g.owners) (ht : t ∈ g.owners) (ne : s ≠ t) :
    ∃ rs rt es et cs ct, x[s]? = some rs ∧ x[t]? = some rt ∧ rs.val = .owner es cs ∧ rt.val = .owner et ct ∧
      0 < cs.size ∧ 0 < ct.size ∧ rs.bank ≠ rt.bank := by
  obtain ⟨_,_,owners⟩ := g.operands typed rep
  obtain ⟨rs,es,cs,ps,vs⟩ := owners s hs
  obtain ⟨rt,et,ct,pt,vt⟩ := owners t ht
  have fits := (Bool.and_eq_true_iff.mp passed).2
  have a : i.toNat < cs.size := by simpa [Cursor.extent,ps,vs] using of_decide_eq_true (List.all_eq_true.mp fits s hs)
  have b : i.toNat < ct.size := by simpa [Cursor.extent,pt,vt] using of_decide_eq_true (List.all_eq_true.mp fits t ht)
  exact ⟨rs,rt,es,et,cs,ct,ps,pt,vs,vt,by omega,by omega,Copy.banks_ne rep ne ps pt⟩

structure Plan (p : Reach.Procedure) where
  header : Nat
  body : Region
  precedes : header < body.first
  guard : Guard
  cmp : Cmp
  reversed : Bool
  yes : Nat
  no : Nat
  taken : (if prefixArm cmp reversed then yes else no) = body.first
  ctx : Standard.Ctx
  located : let args := ordered reversed (.reg guard.index) guard.limit
            p.source.blocks[header]? = some (ctx, .prim (.inl (.system (.test cmp args.1 args.2))) yes no)
  emitted : let args := ordered reversed (.reg guard.index) guard.limit
            (p.code[header]?).join = some (.prim (.inl (.system (.test cmp args.1 args.2))) yes no)
  typed : guard.typed ctx.1.1 = true
  table : Array (Option Bounds.Facts)
  closed : Bounds.solve (body.graph (Bounds.graph p.source)) guard.facts = some table

theorem Plan.enter {plan : Plan p} (index : (IR.Arg.reg plan.guard.index).eval x = some i)
    (limit : plan.guard.limit.eval x = some n) (passed : plan.guard.passes i n (Cursor.extent x) = true) :
    let args := ordered plan.reversed (.reg plan.guard.index) plan.guard.limit
    let arm := prefixArm plan.cmp plan.reversed
    exec (.test plan.cmp args.1 args.2) x env = some (arm,x) ∧
      (if arm then plan.yes else plan.no) = plan.body.first ∧ Bounds.Holds plan.guard.facts x := by
  have raw := plan.guard.enter plan.cmp plan.reversed (env := env) index limit passed
  exact ⟨raw.1,plan.taken,raw.2⟩

def Plan.elides (plan : Plan p) (pc : Nat) (stmt : Constants.Statement) :=
  plan.body.contains pc && ((plan.table[pc-plan.body.first]?).join).any fun facts =>
    (Bounds.access stmt).any fun (s,idx) => Bounds.proves facts s idx

/-- The actual emitted operand is in bounds at every source visit inside this
    copy. Backedges to the header must establish a fresh set of entry facts. -/
theorem Plan.elides_sound {plan : Plan p} (index : (IR.Arg.reg plan.guard.index).eval start = some i)
    (limit : plan.guard.limit.eval start = some n) (passed : plan.guard.passes i n (Cursor.extent start) = true)
    (trace : Path plan.body (Bounds.graph p.source) start pc x) (access : Bounds.access stmt = some (s,idx))
    (elided : plan.elides pc stmt = true) : Bounds.InBounds x s idx := by
  have allowed := (Bool.and_eq_true_iff.mp elided).2
  change ((plan.table[pc-plan.body.first]?).join).any (fun facts => (Bounds.access stmt).any fun (s,idx) => Bounds.proves facts s idx) = true at allowed
  cases hit : (plan.table[pc-plan.body.first]?).join with
  | none => rw [hit] at allowed; contradiction
  | some facts =>
    rw [hit] at allowed
    have proof : Bounds.proves facts s idx = true := by simpa [access] using allowed
    exact Bounds.inBounds_on_visit plan.closed (plan.enter (env := true) index limit passed).2.2 trace.localVisit.2 hit proof

private def Plan.stableBody (plan : Plan p) (s : Nat) :=
  (List.range plan.body.size).all fun j =>
    (p.source.blocks[plan.body.first + j]?).any fun (_,stmt) => Descriptors.stable s stmt

/-- Owners live only at the loop header can be cached while traversing its
    body. Owners already cached by the procedure need no new declaration. -/
def Plan.captures (plan : Plan p) (existing : List Nat) :=
  plan.guard.owners.filter fun s => !existing.contains s && plan.stableBody s

private theorem Plan.stable_at {plan : Plan p} {ctx : Standard.Ctx} {stmt : Constants.Statement} (selected : s ∈ plan.captures existing)
    (covered : pc = plan.header ∨ plan.body.In pc) (atPC : p.source.blocks[pc]? = some (ctx,stmt)) :
    Descriptors.stable s stmt = true := by
  rcases covered with rfl | ⟨lo,hi⟩
  · cases Option.some.inj (plan.located.symm.trans atPC)
    rfl
  · have all := (Bool.and_eq_true_iff.mp (List.mem_filter.mp selected).2).2
    have offset : pc - plan.body.first < plan.body.size := by omega
    have same : plan.body.first + (pc - plan.body.first) = pc := by omega
    simpa [same, atPC] using List.all_eq_true.mp all _ (List.mem_range.mpr offset)

/-- Any sequence of real instructions between the snapshot and the next
    departure from the hot code, including repeated trips through the header. -/
inductive Resident (plan : Plan p) (start : State) : Nat → State → Prop where
  | capture : Resident plan start plan.header start
  | step : Resident plan start pc x → (pc = plan.header ∨ plan.body.In pc) →
      p.source.blocks[pc]? = some (ctx,stmt) → Descriptors.Next stmt x y → Resident plan start dst y

theorem Plan.snapshot_sound {plan : Plan p} (selected : s ∈ plan.captures existing)
    (visit : Resident plan start pc x) : Descriptors.descriptor x s = Descriptors.descriptor start s := by
  induction visit with
  | capture => rfl
  | step _ covered atPC effect ih => exact (Descriptors.stable_next (plan.stable_at selected covered atPC) effect).trans ih

def direct : Constants.Statement → Bool
  | .prim (.inl (.system op)) .. => match op with
    | .set .. | .ctz .. | .bin .. | .test .. | .load .. | .store .. | .clear .. => true
    | _ => false
  | .jump .. | .ret .. => true
  | _ => false

private def atHeader (p : Reach.Procedure) (header : Nat) (ctx : Standard.Ctx) (cmp : Cmp) (reversed : Bool)
    (i : Nat) (limit : Arg) (yes no : Nat)
    (raw : let a := ordered reversed (.reg i) limit
           p.source.blocks[header]? = some (ctx, .prim (.inl (.system (.test cmp a.1 a.2))) yes no))
    (kept : let a := ordered reversed (.reg i) limit
            (p.code[header]?).join = some (.prim (.inl (.system (.test cmp a.1 a.2))) yes no)) :
    Option (Plan p) := do
  let first := if prefixArm cmp reversed then yes else no
  let pcs := (List.range (min 16 (p.code.size - first))).map (first + ·)
  let back ← pcs.reverse.find? fun pc => (Reach.successors p.code pc).contains header
  let body : Region := ⟨first, back + 1 - first⟩
  let inside := pcs.take body.size
  guard (inside.all fun pc => (p.code[pc]?).join.all direct)
  let accesses := inside.filterMap fun pc => do
    guard (!p.bounded[pc]?.getD false)
    let stmt ← (p.code[pc]?).join
    let (slot,idx) ← Bounds.access stmt
    guard (idx == .reg i && ctx.1.1[slot]? == some .owner)
    return (pc, slot, stmt)
  guard (accesses.length ≥ 2)
  let gate : Guard := ⟨i,limit,((accesses.map fun (_,s,_) => s).eraseDups).take 2⟩
  if good : header < first ∧ gate.typed ctx.1.1 = true then
    match solved : Bounds.solve (body.graph (Bounds.graph p.source)) gate.facts with
    | some table =>
      let plan : Plan p := ⟨header,body,good.1,gate,cmp,reversed,yes,no,rfl,ctx,raw,kept,good.2,table,solved⟩
      guard (accesses.countP (fun (pc,_,stmt) => plan.elides pc stmt) ≥ 2)
      return plan
    | none => none
  else none

private def orientations (p : Reach.Procedure) (pc : Nat) (ctx : Standard.Ctx) (cmp : Cmp) (a b : Arg) (yes no : Nat)
    (raw : p.source.blocks[pc]? = some (ctx, .prim (.inl (.system (.test cmp a b))) yes no))
    (kept : (p.code[pc]?).join = some (.prim (.inl (.system (.test cmp a b))) yes no)) : Option (Plan p) :=
  (match ha : a with
   | .reg i => atHeader p pc ctx cmp false i b yes no (by simpa [ordered, ha] using raw) (by simpa [ordered, ha] using kept)
   | .lit _ => none) <|>
  (match hb : b with
   | .reg i => atHeader p pc ctx cmp true i a yes no (by simpa [ordered, hb] using raw) (by simpa [ordered, hb] using kept)
   | .lit _ => none)

private def candidate (p : Reach.Procedure) (header : Nat) : Option (Plan p) := do
  match raw : p.source.blocks[header]?, kept : (p.code[header]?).join with
  | some (ctx, .prim (.inl (.system (.test cmp a b))) yes no),
    some (.prim (.inl (.system (.test c l r))) y n) =>
    if same : c = cmp ∧ l = a ∧ r = b ∧ y = yes ∧ n = no then
      orientations p header ctx cmp a b yes no raw (by
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same
        exact kept)
    else none
  | _, _ => none

/-- Scan at most one short copy per procedure. The lexical window bounds code
    growth. Only the closed per-iteration solution licenses a removed check. -/
def select (p : Reach.Procedure) : Option (Plan p) := do
  guard (p.code.size ≤ 96)
  p.code.toList.zipIdx.findSome? fun (stmt, pc) => do
    let some (.prim (.inl (.system (.test _ _ _))) ..) := stmt | none
    candidate p pc

end Vive.Optimize.LoopVersion
