-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.ReferenceHistory

namespace Vive.Core.Reference.Provider

/-- A caller proof chooses the observations it needs at the foreign
    boundary. The obligation can be conditional on valid inputs. -/
abbrev Supply := Proc → Slots → Bool → Slots → Prop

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
  | scheduled (prior : History p policy supplied proc start pc s)
      (site : proc.code[pc]? = some (.step op yes no)) (raw : Observed proc.decl op s ok next) :
      History p policy supplied proc start (if ok then yes else no) next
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

/-- A weaker provider contract admits every response of the stronger one. -/
abbrev Supply.Implies (strong weak : Supply) := ∀ d args ok out, strong d args ok out → weak d args ok out

theorem History.transport (path : History p policy provided q start pc s) (allow : Supply.Implies provided accepted) :
    History p policy accepted q start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ site prior => exact .jump prior site
  | op _ site raw prior => exact .op prior site raw
  | denied _ site eligible prior => exact .denied prior site eligible
  | scheduled _ site ran prior => exact .scheduled prior site ran
  | windowRefused _ site no prior => exact .windowRefused prior site no
  | call _ site prep found _ ret prior body => exact .call prior site prep found body ret
  | native _ site prep found leaf given prior => exact .native prior site prep found leaf (allow _ _ _ _ given)

theorem History.lift (path : Reference.History p policy proc start pc s) :
    History p policy supplied proc start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ ins prior => exact .jump prior ins
  | op _ ins ran prior => exact .op prior ins ran
  | windowRefused _ ins refusal prior => exact .windowRefused prior ins refusal
  | call _ ins prep found _ ret prior body => exact .call prior ins prep found body ret

theorem History.toRaw (path : History p policy supplied proc start pc s) :
    Analysis.Visit (RawStep proc policy) start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | scheduled _ atPC obs prior => exact .next prior (.scheduled atPC obs)
  | denied _ atPC eligible prior => exact .next prior (.denied atPC (mayDeny eligible))
  | windowRefused _ atPC _ prior => exact .next prior (.windowRefused atPC)
  | call _ atPC _ _ _ _ prior _ | native _ atPC _ _ _ _ prior => exact .next prior (.call atPC _ _)

theorem History.frame_size (path : History p policy supplied proc start pc s) : s.size = start.size :=
  RawStep.size path.toRaw

end Vive.Core.Reference.Provider
