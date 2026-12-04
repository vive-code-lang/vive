-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Groups.Rules

/-! A group can initialize, pass, receive, mutate and release live
word owners across arbitrary call depths. The source and native
bounds must agree at each read and write. -/
namespace Vive.Core.Native.MappedC.Owners.Groups

open Bodies (Context Row hasWord emit erase)
open Vive.C.Mapped.Body (Block)

private def fall : Block → Option String
  | .owner (.load _ _ _ _ no) | .owner (.store _ _ _ _ no) => no
  | _ => none

private def owner? (graph : Checked) (w : Context) (pc : Nat) (i : Instr) (b : Block) : Option (PLift (Handles graph w pc i b)) :=
  match i with
  | .step (.alloc d x) y n =>
    if h : b = .owner (.allocate {flavor := .zeroed} d x (C.label y) (C.label n)) ∧
        hasWord (w.row pc) x ∧ creates w pc d y n then
      some ⟨h.1.symm ▸ .new h.2.1 h.2.2⟩ else none
  | .step (.fromWords d xs) y n =>
    if h : b = .owner (.fromWords d xs (C.label y) (C.label n)) ∧ (∀ x ∈ xs,hasWord (w.row pc) x) ∧
        xs.length.toUInt64.toNat = xs.length ∧ creates w pc d y n then
      some ⟨h.1.symm ▸ .supply h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | .step (.load d src idx) y n =>
    let no := fall b
    if h : b = .owner (.load d src idx (C.label y) no) ∧ access graph w pc src idx n no ∧ gives w pc d y .word then
      some ⟨h.1.symm ▸ .read h.2.1 h.2.2⟩ else none
  | .step (.store src idx x) y n =>
    let no := fall b
    if h : b = .owner (.store src idx x (C.label y) no) ∧
        access graph w pc src idx n no ∧ hasWord (w.row pc) x ∧ gives w pc src y .fullOwner then
      some ⟨h.1.symm ▸ .write h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | .step (.move src d) y _ =>
    if h : b = .assign d (.value (.reg src)) (C.label y) ∧ moves w pc src d y then
      some ⟨h.1.symm ▸ .move h.2⟩ else none
  | .step (.drop d) y _ =>
    if h : b = .owner (.drop d (C.label y)) ∧ frees w pc d y then
      some ⟨h.1.symm ▸ .free h.2⟩ else none
  | _ => none

def local? (graph : Checked) (w : Context) (pc : Nat) (i : Instr) (b : Block) : Option (PLift (Handles graph w pc i b)) :=
  match b with
  | .owner (.vector op) => (Vectors.inspect w pc i op).map fun h => ⟨.vector h.down⟩
  | other => owner? graph w pc i other

abbrev Group (u : Bodies.Inventory) (key : Bodies.Key) := Bodies.Group u key (Handles u.graph)
def inspect (u : Bodies.Inventory) (key : Bodies.Key) : Result (Group u key) :=
  Bodies.group u key (Handles u.graph) (local? u.graph)

end Vive.Core.Native.MappedC.Owners.Groups
