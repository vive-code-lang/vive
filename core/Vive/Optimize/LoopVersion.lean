import Vive.Optimize.Reach
import Vive.Optimize.Copy

namespace Vive.Optimize.LoopVersion

open Language System

abbrev Procedure := Proc Standard.Ctx Standard.Op Standard.Cut

/-- A nonempty word count fits each of the selected input owners. -/
structure Guard where
  limit : Nat
  owners : List Nat

def Guard.typed (g : Guard) (ctx : Ctx) :=
  ctx[g.limit]? == some .word && g.owners.all (fun s => ctx[s]? == some .owner)

def Guard.passes (g : Guard) (count : Word) (length : Nat → Nat) :=
  count != 0 && g.owners.all (fun s => decide (count.toNat ≤ length s))

def Guard.facts (g : Guard) : Bounds.Facts := g.owners.map fun s => .floor s (.reg g.limit)

theorem Guard.entry_sound {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x)
    (word : (Arg.reg g.limit).eval x = some count) (passed : g.passes count (Cursor.extent x) = true) :
    Bounds.Holds g.facts x := by
  intro f member
  obtain ⟨s, selected, rfl⟩ := List.mem_map.mp member
  have slot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp typed).2 s selected
  obtain ⟨r, present, kind⟩ := rep.slotAt (beq_iff_eq.mp slot)
  have bound := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp passed).2 s selected)
  cases tag : r.val with
  | vacant | word => simp [tag, Val.kind] at kind
  | owner epoch cells =>
    exact ⟨count, cells.size, word, ⟨r,epoch,cells,present,tag,rfl⟩,
      by simpa [Cursor.extent,present,tag] using bound⟩

/-- Even when the test fails, every word and length it reads has its entry kind. -/
theorem Guard.operands {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x) :
    (∃ n, (Arg.reg g.limit).eval x = some n) ∧
    ∀ s ∈ g.owners, ∃ r e cells, x[s]? = some r ∧ r.val = .owner e cells := by
  refine ⟨rep.wordAt (beq_iff_eq.mp (Bool.and_eq_true_iff.mp typed).1), ?_⟩
  intro s member
  obtain ⟨r, present, kind⟩ := rep.slotAt (beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp typed).2 s member))
  cases tag : r.val with
  | vacant | word => simp [tag, Val.kind] at kind
  | owner e cells => exact ⟨r,e,cells,present,tag⟩

/-- The native adapter gives separate allocations to nonempty live owners.
    The guard provides nonempty lengths and the representation distinct banks. -/
theorem Guard.separate {g : Guard} (typed : g.typed ctx = true) (rep : Rep territory ctx x)
    (passed : g.passes count (Cursor.extent x) = true) (hs : s ∈ g.owners) (ht : t ∈ g.owners) (ne : s ≠ t) :
    ∃ rs rt es et cs ct, x[s]? = some rs ∧ x[t]? = some rt ∧ rs.val = .owner es cs ∧ rt.val = .owner et ct ∧
      0 < cs.size ∧ 0 < ct.size ∧ rs.bank ≠ rt.bank := by
  obtain ⟨_,owners⟩ := g.operands typed rep
  obtain ⟨rs,es,cs,ps,vs⟩ := owners s hs
  obtain ⟨rt,et,ct,pt,vt⟩ := owners t ht
  obtain ⟨nonzero,fits⟩ := Bool.and_eq_true_iff.mp passed
  have nz : count.toNat ≠ 0 := fun h => (bne_iff_ne.mp nonzero) (UInt64.toNat_inj.mp h)
  have a : count.toNat ≤ cs.size := by simpa [Cursor.extent,ps,vs] using of_decide_eq_true (List.all_eq_true.mp fits s hs)
  have b : count.toNat ≤ ct.size := by simpa [Cursor.extent,pt,vt] using of_decide_eq_true (List.all_eq_true.mp fits t ht)
  exact ⟨rs,rt,es,et,cs,ct,ps,pt,vs,vt,by omega,by omega,Copy.banks_ne rep ne ps pt⟩

/-- The only additional guard omissions in a clone come from this solved
    source graph. Limit facts can be killed even on the first iteration. -/
structure Plan (f : Procedure) where
  guard : Guard
  typed : guard.typed f.entry.1.1 = true
  bounded : Array Bool
  computed : bounded = Bounds.analyzeFrom f guard.facts

def Plan.elides (p : Plan f) (pc : Nat) (stmt : Constants.Statement) :=
  let actual := Bounds.access stmt
  actual.isSome && p.bounded[pc]?.getD false &&
    (f.blocks[pc]?.bind fun b => Bounds.access b.2) == actual

/-- This is the index used by the emitted access, even when a previous pass
    has rewritten another operand. All visits from the guarded entry qualify. -/
theorem Plan.elides_sound {p : Plan f} (rep : Rep territory f.entry.1.1 start)
    (word : (Arg.reg p.guard.limit).eval start = some count)
    (passed : p.guard.passes count (Cursor.extent start) = true)
    (trace : Visit (Bounds.Step (Bounds.graph f)) start pc x)
    (access : Bounds.access stmt = some (s,i)) (elided : p.elides pc stmt = true) : Bounds.InBounds x s i := by
  simp only [elides, access, Option.isSome_some, Bool.true_and, Bool.and_eq_true_iff, beq_iff_eq] at elided
  obtain ⟨atBounds, same⟩ := elided
  obtain ⟨⟨ctx,ins⟩, located, source⟩ := Option.bind_eq_some.mp same
  apply Bounds.analyzeFrom_sound (p.guard.entry_sound p.typed rep word passed) trace located source
  simpa [← p.computed] using (Option.getD_eq_iff.mp atBounds)

private def leaf : Constants.Statement → Bool
  | .prim (.inl (.system op)) .. => match op with
    | .set .. | .ctz .. | .bin .. | .test .. | .load .. | .store .. | .clear .. => true
    | _ => false
  | .jump .. | .ret .. => true
  | _ => false

private def forTest (p : Reach.Procedure) (header idx limit : Nat) : Option (Plan p.source) := do
  let back ← (List.range p.code.size).find? fun pc =>
    header < pc && (Reach.successors p.code pc).any (· ≤ header)
  let accesses := (List.range (back + 1)).filterMap fun pc => do
    guard (header < pc && !p.bounded[pc]?.getD false)
    let stmt ← (p.code[pc]?).join
    let (slot, i) ← Bounds.access stmt
    guard (i == .reg idx && p.source.entry.1.1[slot]? == some .owner)
    return (pc, slot, stmt)
  guard (accesses.length ≥ 2)
  let g : Guard := ⟨limit, ((accesses.map fun (_,s,_) => s).eraseDups).take 2⟩
  if typed : g.typed p.source.entry.1.1 then
    let plan : Plan p.source := ⟨g, typed, Bounds.analyzeFrom p.source g.facts, rfl⟩
    guard (accesses.countP (fun (pc,_,stmt) => plan.elides pc stmt) ≥ 2)
    return plan
  else none

/-- Version at most one small leaf. A backward edge and two newly removable
    checks in its range pay for a second body. This search is a cost heuristic;
    the entry test and the bounds solver license every individual omission. -/
def select (p : Reach.Procedure) : Option (Plan p.source) := do
  let inputs := p.source.entry.1.1
  guard (p.code.size ≤ 24 && inputs.contains .owner && inputs.contains .word && p.code.all (fun stmt => stmt.all leaf))
  p.code.toList.zipIdx.findSome? fun (stmt, pc) => do
    let some (.prim (.inl (.system (.test .lt (.reg i) (.reg n)))) ..) := stmt | none
    forTest p pc i n

end Vive.Optimize.LoopVersion
