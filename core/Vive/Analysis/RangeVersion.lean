import Vive.Analysis.LoopVersion
import Vive.Analysis.CursorBounds

namespace Vive.Analysis.RangeVersion

open Vive.Model.Optimization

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

theorem Guard.seed_sound {g : Guard} (index : (Vive.Core.IR.Arg.reg g.index).eval x = some i) (limit : g.limit.eval x = some n)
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
theorem Plan.elides_sound {plan : Plan p} (index : (Vive.Core.IR.Arg.reg plan.guard.index).eval start = some i)
    (limit : plan.guard.limit.eval start = some n) (passed : plan.guard.passes i n (Cursor.extent start plan.guard.owner) = true)
    (trace : Path plan.region (Bounds.graph p.source) start pc x) (access : Bounds.access stmt = some (s,a))
    (argument : ∃ w, a.eval x = some w) (elided : plan.elides pc stmt = true) : Bounds.InBounds x s a :=
  Cursor.admitted_sound plan.closed (plan.guard.seed_sound index limit passed) trace.localVisit.2 access argument
    (Bool.and_eq_true_iff.mp elided).2

end Vive.Analysis.RangeVersion
