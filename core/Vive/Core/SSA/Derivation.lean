-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder
import Vive.Core.SSA.Joins
import Vive.Core.SSA.Substitution
import Std.Data.TreeMap.Lemmas

/-! A derivation of a demanded SSA name before parameter normalization.
    Each definition belongs to an entry, an instruction exit, a copy
    or a join. Traversal within a block uses the indexed last write.
    A recursive query can terminate at its own provisional parameter. -/
namespace Vive.Core.SSA.Builder

@[inline] def CFG.previous (cfg : CFG) (pc slot : Nat) : Option (Nat × Definition) :=
  let head := cfg.heads[pc]!
  if head != pc then cfg.localWrite? head pc slot else none

mutual
  inductive Named (cfg : CFG) : Nat → Nat → Value → Prop where
    | fixed (hold : cfg.fixedInputs[i]! = true) : Named cfg pc i (.input i)
    | parameter : Named cfg pc i (.param pc i)
    | orphan (none_ : cfg.predecessors[pc]! = []) : Named cfg pc i .vacant
    | write (hit : cfg.previous pc i = some (atPC,.value v)) : Named cfg pc i v
    | copied (hit : cfg.previous pc i = some (atPC,.copy src)) (source : Named cfg atPC src v) : Named cfg pc i v
    | rewind (distinct : cfg.heads[pc]! ≠ pc) (none_ : cfg.previous pc i = none) (start : Named cfg cfg.heads[pc]! i v) : Named cfg pc i v
    | sole (only_ : cfg.predecessors[pc]! = [e]) (src : Incoming cfg e i v) : Named cfg pc i v
    | earlier (only_ : cfg.predecessors[pc]! = [e]) (src : Incoming cfg cfg.sharedIncoming[pc]! i v) : Named cfg pc i v
    | common (rows : List (Edge × Value)) (order : rows.map Prod.fst = cfg.predecessors[pc]!.reverse)
        (sources : ∀ e w, (e,w) ∈ rows → Incoming cfg e i w)
        (eq : (Value.param pc i).commonIncoming? (rows.map Prod.snd) = some v) : Named cfg pc i v

  inductive Incoming (cfg : CFG) : Edge → Nat → Value → Prop where
    | entry : Incoming cfg .entry i (if cfg.entry[i]! then .input i else .vacant)
    | write (hit : cfg.effects[pc]!.definition exit i = some (.value v)) : Incoming cfg (.from pc exit) i v
    | copied (hit : cfg.effects[pc]!.definition exit i = some (.copy src)) (source : Named cfg pc src v) :
        Incoming cfg (.from pc exit) i v
    | kept (none_ : cfg.effects[pc]!.definition exit i = none) (source : Named cfg pc i v) :
        Incoming cfg (.from pc exit) i v
end

theorem Named.head {cfg : CFG} (none_ : cfg.previous pc i = none) (start : Named cfg cfg.heads[pc]! i v) : Named cfg pc i v := by
  by_cases eq : cfg.heads[pc]! = pc
  · rw [eq] at start; exact start
  exact .rewind eq none_ start

abbrev Name (cfg : CFG) (pc i : Nat) := {v // Named cfg pc i v}
abbrev InputName (cfg : CFG) (e : Edge) (i : Nat) := {v // Incoming cfg e i v}

instance : Nonempty (Name cfg pc i) := ⟨⟨_,.parameter⟩⟩

private def initial (cfg : CFG) (edge : Edge) (slot : Nat) : InputName cfg edge slot :=
  match edge with
  | .entry => ⟨if cfg.entry[slot]! then .input slot else .vacant,.entry⟩
  | .from pc exit =>
    match h : cfg.effects[pc]!.definition exit slot with
    | none => ⟨.param pc slot,.kept h .parameter⟩
    | some (.value v) => ⟨v,.write h⟩
    | some (.copy src) => ⟨.param pc src,.copied h .parameter⟩

instance : Inhabited (InputName cfg e i) := ⟨initial cfg e i⟩

inductive Supplied (cfg : CFG) : Parameter → Prop where
  | pack (pc i : Nat) (rows : List (Edge × Value)) (order : rows.map Prod.fst = cfg.predecessors[pc]!.reverse)
      (sources : ∀ e v, (e,v) ∈ rows → Incoming cfg e i v) :
      Supplied cfg (Parameter.pack (.param pc i) (rows.map Prod.fst) rows.length rows)

theorem Supplied.built (origin : Supplied cfg p) : Parameter.Built p := by
  cases origin; exact .fresh _ _

abbrev Parameters (cfg : CFG) := {ps : Array Parameter // ∀ p ∈ ps, Supplied cfg p}

def Parameters.empty : Parameters cfg := ⟨#[],by simp⟩

@[inline] def Parameters.batch (p : Parameters cfg) : Parameter.Batch :=
  ⟨p.val,fun x h => (p.property x h).built⟩

@[inline] def Parameters.push (ps : Parameters cfg) (key : Value) (plan : List Edge × Nat) (rows : List (Edge × Value))
    (new_ : Supplied cfg (Parameter.pack key plan.1 plan.2 rows)) : Parameters cfg :=
  ⟨ps.1.push (Parameter.pack key plan.1 plan.2 rows),by
    intro p member
    rcases Array.mem_push.mp member with kept | rfl
    · exact ps.2 p kept
    exact new_⟩

end Vive.Core.SSA.Builder
