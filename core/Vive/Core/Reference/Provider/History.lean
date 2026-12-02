-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call
import Vive.Core.ReferenceHistory

namespace Vive.Core.Reference.Provider

/-- A caller proof chooses the observations it needs at the foreign
    boundary. The obligation can be conditional on valid inputs. -/
abbrev Supply := Proc → Slots → Bool → Slots → Prop

/-- The scheduler can deny an allocation before the value machine
    consults its own policy or decline an individual worker launch. -/
def allocation (op : Op) := op matches .alloc .. | .fromWords .. | .reserve ..

def canRefuse (op : Op) := allocation op || (op matches .joinStart)

/-- The intraprocedural projection also records returns of declared
    native leaves. The ordinary machine follows the empty supply. -/
inductive History (p : Checked) (policy : RunPolicy) (supplied : Supply) :
    CheckedProc → Slots → Nat → Slots → Prop where
  | entry : History p policy supplied proc s 0 s
  | jump (prior : History p policy supplied proc start pc s)
      (instr : proc.code[pc]? = some (.jump dst)) : History p policy supplied proc start dst s
  | op (prior : History p policy supplied proc start pc s) (instr : proc.code[pc]? = some (.step op yes no))
      (raw : runOp policy s m op = .ok out) :
      History p policy supplied proc start (if out.ok then yes else no) out.slots
  | denied (prior : History p policy supplied proc start pc s)
      (site : proc.code[pc]? = some (.step op yes no)) (eligible : canRefuse op = true) :
      History p policy supplied proc start no s
  | windowRefused (prior : History p policy supplied proc start pc s)
      (instr : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no))
      (refused : prepareCall s args (w :: ws) = .ok none) : History p policy supplied proc start no s
  | call (prior : History p policy supplied proc start pc s) (instr : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall s args windows = .ok (some (values,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (body : History p policy supplied callee (entrySlots callee values) ret returned)
      (exitAt : callee.code[ret]? = some (.ret ok)) :
      History p policy supplied proc start (if ok then yes else no) (restoreArgs (moveArgs s args) args (restoreParents parents returned))
  | native (prior : History p policy supplied proc start pc s)
      (instr : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall s args windows = .ok (some (values,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (leaf : callee.decl.nativeLeaf = some provider) (given : supplied callee.decl values ok returned) :
      History p policy supplied proc start (if ok then yes else no) (restoreArgs (moveArgs s args) args (restoreParents parents returned))

theorem History.lift (path : Reference.History p policy proc start pc s) :
    History p policy supplied proc start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ ins prior => exact .jump prior ins
  | op _ ins ran prior => exact .op prior ins ran
  | windowRefused _ ins refusal prior => exact .windowRefused prior ins refusal
  | call _ ins prep found _ ret prior body => exact .call prior ins prep found body ret

end Vive.Core.Reference.Provider
