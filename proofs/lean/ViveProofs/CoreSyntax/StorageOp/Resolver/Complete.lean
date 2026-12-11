-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes
import ViveProofs.CoreSyntax.StorageOp.Resolver.Numeric
import ViveProofs.CoreSyntax.StorageOp.Resolver.Ordinary
import ViveProofs.CoreSyntax.StorageOp.Resolver.Library

/-! Complete operation resolution. Each accepted command has
    an exact relational meaning, including generated, protocol
    and bank instructions. The relation takes the record table
    and operand scope of the actual checked procedure. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope resolveOp resolveOrdinaryOp)
open Vive.Std.Primitives (lower)
open Vive.Frontend (bankOperation)

def Value (rs : List Record) (s : OperandScope) (words : List String) (op : Op) :=
  Numeric s words op ∨ Physical rs s words op

theorem Value.read (h : Value p.records s ws op) : resolveOp p s ws = .ok op := h.elim Numeric.read Physical.read

theorem Value.lexical_on (names : NamesOn s ws) (env : NominalNames rs) (v : Value rs s ws op) : Form ws :=
  v.elim (Numeric.lexical_on names) (Physical.lexical_on names env)

theorem Value.lexical (names : Names s) (env : NominalNames rs) (v : Value rs s ws op) : Form ws :=
  Value.lexical_on (names.on _) env v

def Meaning (rs : List Record) (s : OperandScope) (words : List String) (op : Op) :=
  Value rs s words op ∨ Generated.Meaning rs s words op ∨ Imported s words op ∨ Bank s words op

private theorem ordinary (h : resolveOrdinaryOp p s ws = .ok op) : Meaning p.records s ws op :=
  (ordinary_iff.mp h).elim (fun v => .inl (.inr v)) (fun g => .inr (.inl g))

private theorem remaining {lib bank : Bool} (s : OperandScope)
    (h : (if lib then (do return Op.protocol (←lower s.decl.imports (SystemOp.names s.decl) ws))
          else if bank then (do return Op.bank (←bankOperation (SystemOp.names s.decl) ws))
          else resolveOrdinaryOp p s ws) = .ok op) : Meaning p.records s ws op := by
  split at h
  · exact .inr (.inr (.inl ((imported_iff s).mp h)))
  · split at h
    · exact .inr (.inr (.inr ((bank_iff s).mp h)))
    · exact ordinary h

theorem resolve_iff : resolveOp p s ws = .ok op ↔ Meaning p.records s ws op := by
  constructor
  · intro read
    have raw := read
    unfold resolveOp at read
    split at read
    · split at read
      · rename_i fn tag
        rw [Integer.parse_iff.mp tag]
        exact .inl (.inl (.integer (Integer.resolve_iff.mp read)))
      · contradiction
    · split at read
      · rename_i fn tag
        have eq := (IR.LaneOp.parse?_iff ..).mp tag
        rw [eq] at raw ⊢
        exact .inl (.inl (.lane ((Lane.checked_iff fn).mp raw)))
      · contradiction
    · exact .inl (.inl (.float (Floating.resolve_iff.mp read)))
    · simp only [pure_bind,bind_pure] at read
      split at read
      · split at read
        · exact .inl (.inl (.float (Floating.resolve_iff.mp read)))
        · exact remaining s read
      · exact remaining s read
    · exact ordinary read
  · rintro (v|g|lib|bank)
    · exact v.read
    · exact Generated.read g
    · exact lib.read
    · exact bank.read

theorem unique (a : Meaning rs s ws x) (b : Meaning rs s ws y) : x = y := by
  let p : Program := { records := rs }
  exact Except.ok.inj (((resolve_iff (p := p)).mpr a).symm.trans (resolve_iff.mpr b))

theorem records (same : p.records = q.records) :
    resolveOp p s ws = .ok op ↔ resolveOp q s ws = .ok op := by
  rw [resolve_iff,resolve_iff,same]

theorem refused_iff : (∃ e, resolveOp p s ws = .error e) ↔ ¬∃ op, Meaning p.records s ws op := by
  simp only [←resolve_iff]
  cases resolveOp p s ws <;> simp

end ViveProofs.CoreSyntax.StorageOp.Resolver
