-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Roles

/-! A family shares a list of mandatory operand roles and an
    optional repeated role. Together these determine the entire
    command, from opcode through its final argument. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Fits : List Role → Option Role → List String → Prop
  | [], none, ws => ws = []
  | [], some t, ws => ∀ w ∈ ws, t.valid w
  | _::_, _, [] => False
  | t::ts, rest, w::ws => t.valid w ∧ Fits ts rest ws

instance fitsDecision : Decidable (Fits ts rest ws) :=
  match ts, rest, ws with
  | [], none, ws => inferInstanceAs (Decidable (ws = []))
  | [], some r, ws => inferInstanceAs (Decidable (∀ w ∈ ws, r.valid w))
  | _::_, _, [] => .isFalse id
  | t::ts, r, w::ws =>
    letI := fitsDecision (ts := ts) (rest := r) (ws := ws)
    inferInstanceAs (Decidable (t.valid w ∧ Fits ts r ws))

structure Family where
  name : String
  others : List String
  args : List Role
  extra : Option Role

def Family.verbs (f : Family) := f.name::f.others

def Family.accepts (f : Family) : List String → Prop
  | [] => False
  | v::args => v ∈ f.verbs ∧ Fits f.args f.extra args

instance : Decidable (Family.accepts f ws) := by cases ws <;> unfold Family.accepts <;> infer_instance

structure Section where
  label : String
  first : Family
  more : List Family

def Section.families (s : Section) := s.first :: s.more

def Section.accepts (s : Section) (ws : List String) :=
  ∃ f ∈ s.families, f.accepts ws

instance : Decidable (Section.accepts s ws) := by unfold Section.accepts; infer_instance

end ViveProofs.CoreSyntax.StorageOp
