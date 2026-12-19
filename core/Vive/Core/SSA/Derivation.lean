-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Index
import Vive.Core.SSA.Joins
import Vive.Core.SSA.Columns

/-! A derivation of a demanded SSA name before parameter normalization.
    Each definition belongs to an entry, an instruction exit, a copy
    or a join. Names propagate through individual incoming edges.
    A recursive query can terminate at its own provisional parameter. -/
namespace Vive.Core.SSA.Builder

mutual
  inductive Named (cfg : CFG) : Nat → Nat → Value → Prop where
    | fixed (hold : cfg.fixedInputs[i]! = true) : Named cfg pc i (.input i)
    | parameter : Named cfg pc i (.param pc i)
    | orphan (none_ : cfg.predecessors[pc]! = []) : Named cfg pc i .vacant
    | sole (only_ : cfg.predecessors[pc]! = [e]) (src : Incoming cfg e i v) : Named cfg pc i v
    | common (rows : List (Edge × Value)) (order : rows.map Prod.fst = cfg.predecessors[pc]!.reverse)
        (sources : ∀ e w, (e,w) ∈ rows → Incoming cfg e i w)
        (eq : (Value.param pc i).commonBy? Prod.snd rows = some v) : Named cfg pc i v

  inductive Incoming (cfg : CFG) : Edge → Nat → Value → Prop where
    | entry : Incoming cfg .entry i (if cfg.entry[i]! then .input i else .vacant)
    | write (hit : cfg.effects[pc]!.definition exit i = some (.value v)) : Incoming cfg (.from pc exit) i v
    | copied (hit : cfg.effects[pc]!.definition exit i = some (.copy src)) (source : Named cfg pc src v) :
        Incoming cfg (.from pc exit) i v
    | kept (none_ : cfg.effects[pc]!.definition exit i = none) (source : Named cfg pc i v) :
        Incoming cfg (.from pc exit) i v
end

abbrev Name (cfg : CFG) (pc i : Nat) := {v // Named cfg pc i v}
abbrev InputName (cfg : CFG) (e : Edge) (i : Nat) := {v // Incoming cfg e i v}

instance : Nonempty (Name cfg pc i) := ⟨⟨_,.parameter⟩⟩

instance : Nonempty (InputName cfg e i) :=
  match e with
  | .entry => ⟨⟨_,.entry⟩⟩
  | .from pc exit =>
    match h : cfg.effects[pc]!.definition exit i with
    | none => ⟨⟨_,.kept h .parameter⟩⟩
    | some (.value v) => ⟨⟨v,.write h⟩⟩
    | some (.copy _) => ⟨⟨_,.copied h .parameter⟩⟩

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

@[inline] def Parameters.push (ps : Parameters cfg) (param : Parameter)
    (new_ : Supplied cfg param) : Parameters cfg :=
  ⟨ps.1.push param,by
    intro p member
    rcases Array.mem_push.mp member with kept | rfl
    · exact ps.2 p kept
    exact new_⟩

end Vive.Core.SSA.Builder
