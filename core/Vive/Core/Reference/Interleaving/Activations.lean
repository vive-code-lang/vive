-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostState

/-! What a scheduler history exposes to a client of the ownership proof.
    The storage invariant for pending results remains private to its reader. -/
namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task)
open FrameOccupancy

structure Site (source : Program) (p : Checked) (names : List String) (f : Machine.Frame) : Prop where
  known : Registered p names f.proc
  typed : Typed source p f
  ordinary : f.proc.decl.nativeLeaf.isSome = false
  unpacks : ∀ {src ids y n vs}, f.proc.code[f.pc]? = some (.step (.unpack src ids) y n) →
    liveAt f.slots src = .ok (.record vs) → ids.length ≤ vs.length
  call : ∀ {name ts xs ws y n child actual parents},
    f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y n) → Machine.findProc p name = .ok child →
    prepareCall f.slots xs ws = .ok (some (actual,parents)) →
    Registered p names child ∧ Composition.Inputs p.records child.decl actual
  dispatch : ∀ {gate left right}, Parallel.site f.proc f.pc = .ok gate →
    Machine.findProc p gate.left.name = .ok left → Machine.findProc p gate.right.name = .ok right →
    (Registered p names left ∧ Composition.Inputs p.records left.decl (gather f.slots gate.left)) ∧
    (Registered p names right ∧ Composition.Inputs p.records right.decl (gather f.slots gate.right))

structure Live (source : Program) (p : Checked) (names : List String) (policy : RunPolicy)
    (q : CheckedProc) (args : Slots) (a : Activation) : Prop where
  history : Current p policy q args a.frame a.stack
  inside : a.frame.pc < a.frame.proc.code.size
  site : Site source p names a.frame
  parked : Suspended source p a.stack
  typedInputs : Composition.Inputs p.records q.decl args

inductive Visits (src : Program) (p : Checked) (names : List String) (policy : RunPolicy) :
    CheckedProc → Slots → Task → Prop
  | active (here : Live src p names policy q args a) : Visits src p names policy q args (.active a)
  | done (arity : args.size = q.decl.args.length) (ret : Returned p policy q args slots ok)
      (out : Composition.Outputs p.records q.decl args ok slots) :
      Visits src p names policy q args (.returned (.returned ok slots) held banks)
  | joining (here : Live src p names policy q args a)
      (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
      (left : Visits src p names policy lp (gather a.frame.slots fork.left) l)
      (right : Visits src p names policy rp (gather a.frame.slots fork.right) r) :
      Visits src p names policy q args (.joining (suspend a fork) fork cut l r)

private theorem Began.live (inputs : Began source p names q args) (safe : Control p names mode)
    (h : Current p policy q args a.frame a.stack) : Live source p names policy q args a := by
  have known := stays safe inputs.registered h.choose_spec.1
  obtain ⟨here,parked⟩ := inputs.frame h
  refine ⟨h,(inputs.current safe h).2,⟨known,here,plain inputs.ordinary h.choose_spec.1,?_,?_,?_⟩,parked,inputs.valid⟩
  · obtain ⟨_,_,resolved,⟨cert⟩⟩ := inputs.body
    exact cert.unpacks resolved inputs.valid h.typed
  · intro _ _ _ _ _ _ _ _ _ at_ target prep
    have member := ((safe.body known).calls at_ (found target)).1
    exact ⟨⟨_,member,found target⟩,inputs.prepare h at_ target prep⟩
  · intro _ _ _ site l r
    obtain ⟨a,b⟩ := inputs.dispatch safe h site l r
    exact ⟨⟨a.registered,a.valid⟩,b.registered,b.valid⟩

theorem Forest.visits (live : Forest source p names policy q args t) (safe : Control p names mode) :
    Visits source p names policy q args t := by
  induction live with
  | active inputs here => exact .active (inputs.live safe here)
  | done inputs ret => exact .done inputs.valid.arity ret (inputs.exit ret)
  | joining inputs here site _ lf rf _ _ l r => exact .joining (inputs.live safe here) site lf rf l r

end Vive.Core.Reference.Interleaving.Hosted

