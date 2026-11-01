import Vive.Optimize.LoopVersion
import Vive.Optimize.CursorBounds

namespace Vive.Optimize.RangeVersion

open Language System LoopVersion

/-- At external entry, the loop's cursor is at or below its stop word, and
    the stop word is a legal index in the owner. -/
structure Guard where
  index : Nat
  limit : Arg
  owner : Nat

def Guard.operands (g : Guard) : LoopVersion.Guard := ⟨g.index,g.limit,[g.owner]⟩
def Guard.passes (_ : Guard) (i n : Word) (length : Nat) := decide (i ≤ n) && decide (n.toNat < length)

def Guard.domain (g : Guard) := Cursor.Domain.ofTerms #[.word (.reg g.index), .word g.limit, .size g.owner]

private def Guard.order (g : Guard) (a b : Cursor.Term) : Cursor.Order :=
  if a = .word (.reg g.index) ∧ b = .word g.limit then .weak
  else if a = .word g.limit ∧ b = .size g.owner then .strict else .unknown

def Guard.seed (g : Guard) (d : Cursor.Domain) : Cursor.Facts := d.keys.map fun (a,b) => g.order a b

theorem Guard.seed_sound {g : Guard} (index : (IR.Arg.reg g.index).eval x = some i) (limit : g.limit.eval x = some n)
    (passed : g.passes i n (Cursor.extent x g.owner) = true) : Cursor.Valid d (g.seed d) x := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp passed
  intro j a b o key cell
  have eq : g.order a b = o := by simpa [Guard.seed, Array.getElem?_map, key] using cell
  subst o
  unfold order
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    simpa [Cursor.Order.holds, Cursor.Term.val, Cursor.value, index, limit] using
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true first)
  · split
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
      simpa [Cursor.Order.holds, Cursor.Term.val, Cursor.value, limit] using of_decide_eq_true last
    · trivial

structure Plan (p : Reach.Procedure) where
  region : Region
  guard : Guard
  exit : Nat
  next : Nat
  ctx : Standard.Ctx
  located : p.source.blocks[region.first]? = some (ctx, .prim (.inl (.system (.test .eq (.reg guard.index) guard.limit))) exit next)
  typed : guard.operands.typed ctx.1.1 = true
  domain : Cursor.Domain
  table : Array (Option Cursor.Facts)
  closed : Cursor.solve domain (region.graph (Bounds.graph p.source)) (guard.seed domain) = some table

def Plan.elides (plan : Plan p) (pc : Nat) (stmt : Constants.Statement) :=
  plan.region.contains pc && Cursor.admitted plan.domain (plan.table[pc-plan.region.first]?).join stmt

/-- The guarded copy includes its header. The closed solver therefore
    accounts for every backedge, even when an iteration changes an operand. -/
theorem Plan.elides_sound {plan : Plan p} (index : (IR.Arg.reg plan.guard.index).eval start = some i)
    (limit : plan.guard.limit.eval start = some n) (passed : plan.guard.passes i n (Cursor.extent start plan.guard.owner) = true)
    (trace : Path plan.region (Bounds.graph p.source) start pc x) (access : Bounds.access stmt = some (s,a))
    (argument : ∃ w, a.eval x = some w) (elided : plan.elides pc stmt = true) : Bounds.InBounds x s a :=
  Cursor.admitted_sound plan.closed (plan.guard.seed_sound index limit passed) trace.localVisit.2 access argument
    (Bool.and_eq_true_iff.mp elided).2

private def candidate (p : Reach.Procedure) (pc : Nat) : Option (Plan p) := do
  match raw : p.source.blocks[pc]? with
  | some (ctx, .prim (.inl (.system (.test .eq (.reg i) stop))) exit next) =>
    let some (.prim (.inl (.system (.test .eq (.reg j) limit))) yes no) := (p.code[pc]?).join | none
    guard (j == i && limit == stop && yes == exit && no == next && next > pc && stop != .reg i)
    let window := (List.range (min 16 (p.code.size - pc))).map (pc + ·)
    let back ← window.reverse.find? fun k => (Reach.successors p.code k).contains pc
    let region : Region := ⟨pc,back + 1 - pc⟩
    let pcs := window.take region.size
    guard (region.contains next && !region.contains exit && pcs.all fun k => (p.code[k]?).join.all LoopVersion.direct)
    let s ← pcs.findSome? fun k => do
      guard (!p.bounded[k]?.getD false)
      let (s,idx) ← Bounds.access (← (p.code[k]?).join)
      guard (idx == .reg i && ctx.1.1[s]? == some .owner)
      return s
    let g : Guard := ⟨i,stop,s⟩
    if typed : g.operands.typed ctx.1.1 = true then
      let d := g.domain
      match checked : Cursor.solve d (region.graph (Bounds.graph p.source)) (g.seed d) with
      | some table =>
        let plan : Plan p := ⟨region,g,exit,next,ctx,raw,typed,d,table,checked⟩
        guard (pcs.any fun k => !p.bounded[k]?.getD false && (p.code[k]?).join.any (plan.elides k))
        return plan
      | none => none
    else none
  | _ => none

def select (p : Reach.Procedure) : Option (Plan p) := do
  guard (p.code.size ≤ 96)
  p.code.toList.zipIdx.findSome? fun (stmt, pc) => do
    let some (.prim (.inl (.system (.test .eq (.reg _) _))) ..) := stmt | none
    candidate p pc

end Vive.Optimize.RangeVersion
