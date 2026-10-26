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
  (Arg.reg g.index).typed ctx && g.limit.typed ctx && g.owners.all (fun s => ctx[s]? == some .owner)

def Guard.passes (g : Guard) (i n : Word) (length : Nat → Nat) :=
  decide (i < n) && g.owners.all (fun s => decide (i.toNat < length s))

def Guard.facts (g : Guard) : Bounds.Facts := g.owners.map fun s => .access s (.reg g.index)

theorem Guard.enter {g : Guard} (index : (Arg.reg g.index).eval x = some i) (limit : g.limit.eval x = some n)
    (passed : g.passes i n (Cursor.extent x) = true) :
    exec (.test .lt (.reg g.index) g.limit) x env = some (true,x) ∧ Bounds.Holds g.facts x := by
  obtain ⟨lt,all⟩ := Bool.and_eq_true_iff.mp passed
  refine ⟨by simp [exec, index, limit, Cmp.eval, lt], ?_⟩
  intro f member
  obtain ⟨s,selected,rfl⟩ := List.mem_map.mp member
  apply Cursor.bound_of_value _ index
  simpa [Cursor.Term.val, Cursor.value, index] using of_decide_eq_true (List.all_eq_true.mp all s selected)

/-- The hot test can read these operands even when it hands the current state
    back to the original header without executing a hot instruction. -/
theorem Guard.operands {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x) :
    (∃ i, (Arg.reg g.index).eval x = some i) ∧ (∃ n, g.limit.eval x = some n) ∧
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
  miss : Nat
  ctx : Standard.Ctx
  located : p.source.blocks[header]? = some (ctx, .prim (.inl (.system (.test .lt (.reg guard.index) guard.limit))) body.first miss)
  emitted : (p.code[header]?).join = some (.prim (.inl (.system (.test .lt (.reg guard.index) guard.limit))) body.first miss)
  typed : guard.typed ctx.1.1 = true
  table : Array (Option Bounds.Facts)
  closed : Bounds.solve (body.graph (Bounds.graph p.source)) guard.facts = some table

def Plan.elides (plan : Plan p) (pc : Nat) (stmt : Constants.Statement) :=
  plan.body.contains pc && ((plan.table[pc-plan.body.first]?).join).any fun facts =>
    (Bounds.access stmt).any fun (s,idx) => Bounds.proves facts s idx

/-- The actual emitted operand is in bounds at every source visit inside this
    copy. Backedges to the header must establish a fresh set of entry facts. -/
theorem Plan.elides_sound {plan : Plan p} (index : (Arg.reg plan.guard.index).eval start = some i)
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
    exact Bounds.inBounds_on_visit plan.closed (plan.guard.enter (env := true) index limit passed).2 trace.localVisit.2 hit proof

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

def Plan.target (plan : Plan p) (capture hot : Bool) (pc dst : Nat) :=
  let space := if hot then (if dst == plan.header || plan.body.contains dst then 1 else 0)
               else if dst == plan.header && pc != plan.header && !plan.body.contains pc then (if capture then 2 else 1) else 0
  space * p.source.blocks.length + dst

/-- The original, hot and capture labels identify the same source successor. -/
theorem Plan.target_source {plan : Plan p} (present : dst < p.source.blocks.length) :
    plan.target capture hot pc dst % p.source.blocks.length = dst := by
  unfold target
  simp [Nat.add_mod, Nat.mod_eq_of_lt present]

theorem Plan.capture_on_entry {plan : Plan p} (outside : plan.body.contains pc = false) (other : pc ≠ plan.header) :
    plan.target true false pc plan.header = 2 * p.source.blocks.length + plan.header := by simp [target, outside, other]

private def direct : Constants.Statement → Bool
  | .prim (.inl (.system op)) .. => match op with
    | .set .. | .ctz .. | .bin .. | .test .. | .load .. | .store .. | .clear .. => true
    | _ => false
  | .jump .. | .ret .. => true
  | _ => false

private def candidate (p : Reach.Procedure) (header : Nat) : Option (Plan p) := do
  match raw : p.source.blocks[header]? with
  | some (ctx, .prim (.inl (.system (.test .lt (.reg i) limit))) first miss) =>
    match kept : (p.code[header]?).join with
    | some (.prim (.inl (.system (.test .lt (.reg j) bound))) yes no) =>
      if same : j = i ∧ bound = limit ∧ yes = first ∧ no = miss then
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
            let plan : Plan p := ⟨header,body,good.1,gate,miss,ctx,raw,by simpa [same.1,same.2.1,same.2.2.1,same.2.2.2] using kept,
              good.2,table,solved⟩
            guard (accesses.countP (fun (pc,_,stmt) => plan.elides pc stmt) ≥ 2)
            return plan
          | none => none
        else none
      else none
    | _ => none
  | _ => none

/-- Scan at most one short copy per procedure. The lexical window bounds code
    growth. Only the closed per-iteration solution licenses a removed check. -/
def select (p : Reach.Procedure) : Option (Plan p) := do
  guard (p.code.size ≤ 96)
  p.code.toList.zipIdx.findSome? fun (stmt, pc) => do
    let some (.prim (.inl (.system (.test .lt (.reg _) _))) ..) := stmt | none
    candidate p pc

end Vive.Optimize.LoopVersion
