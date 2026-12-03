-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Batch
import Vive.Core.Effects.Activation
import Vive.Core.Effects.Traces
import Vive.Core.Reference.InstructionStep

namespace Vive.Core.Effects.Control

variable {contracts : Contracts}
open Progress (Action)

variable {t : Thread} {p : Checked} {q : CheckedProc} {f : Reference.Machine.Frame}

theorem observed_at (site : Frame.Agrees env t.active f) (present : p.procedure f.proc.decl.name = .ok f.proc)
    (local_ : f.proc.decl.nativeLeaf.isSome = false) (fetch : f.proc.code[f.pc]? = some ins) :
    observe p t contracts = instruction p f.proc t ins contracts := by
  simp [observe,site.name,present,local_,site.pc,fetch,bind,Except.bind,pure,Except.pure]

theorem Thread.resolved (hit : t.target p n = .ok q) : p.procedure n = .ok q := by
  unfold target at hit
  split at hit
  · contradiction
  · exact hit

def Follows (env : Handles) (t : Thread) : Action Thread → Reference.Machine.Next → Prop
  | .silent edges, .next f ks _ => ∃ next ∈ edges, Tracks env next f ks
  | .ret b, .stop (.returned ok values) _ => b = ok ∧ Matches env t.active.slots values
  | _,_ => False

theorem Tracks.returned {stack : List Reference.Machine.Continuation} (tracks : Tracks env t f stack) (ok) (mem) :
    Follows env t (t.returned ok) (match stack with
      | [] => .stop (.returned ok f.slots) mem
      | k::ks => .next {k.caller with
          pc := if ok then k.yes else k.no
          slots := Reference.restoreArgs k.caller.slots k.args (Reference.restoreParents k.parents f.slots)} ks mem) := by
  cases saved : t.saved <;> have held := tracks.stack <;> rw [saved] at held
  · cases held
    simp only [Thread.returned,saved,Follows]
    exact ⟨True.intro,tracks.current.slots⟩
  · cases held with
    | push parent rest =>
      simp only [Thread.returned,saved,Follows]
      exact ⟨_,List.mem_cons_self,⟨parent.name,rfl,parent.slots.restore (tracks.current.slots.views _) _⟩,rest⟩

/-- Every ordinary interpreter step is represented. In particular this
    uses the actual per-exit write footprint and the actual stored values. -/
theorem ordinary (tracks : Tracks env t f stack) (present : p.procedure f.proc.decl.name = .ok f.proc)
    (local_ : f.proc.decl.nativeLeaf.isSome = false)
    (ordinary : ∀ y n, f.proc.code[f.pc]? ≠ some (.step .joinStart y n))
    (arity : ∀ op y n, f.proc.code[f.pc]? = some (.step op y n) → Shaped op f.slots)
    (recognized : observe p t contracts = .ok choice)
    (actual : Reference.Machine.advance p policy f stack mem = .ok out) :
    Follows env t choice out := by
  have selected {ins} (site : f.proc.code[f.pc]? = some ins) :=
    (observed_at tracks.current present local_ site).symm.trans recognized
  cases Reference.InstructionStep.observed actual with
  | fault site => have wrong := selected site; contradiction
  | jump site =>
    cases Except.ok.inj (selected site)
    exact ⟨_,List.mem_cons_self,⟨tracks.current.name,rfl,tracks.current.slots⟩,tracks.stack⟩
  | ret site =>
    cases Except.ok.inj (selected site)
    exact tracks.returned _ _
  | refused site refused =>
    obtain ⟨target,_,ok⟩ := Result.bind_ok (selected site)
    cases Except.ok.inj ok
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,⟨tracks.current.name,rfl,tracks.current.slots⟩,tracks.stack⟩
  | call site ready found _ =>
    obtain ⟨callee,search,ok⟩ := Result.bind_ok (selected site)
    have agree := Thread.resolved search
    simp only [Checked.procedure,Checked.findProc?_eq,found,Option.elim_some] at agree
    cases Except.ok.inj agree
    cases Except.ok.inj ok
    refine ⟨_,?_,tracks.call ready⟩
    split <;> simp
  | @op op yes no effect site raw =>
    have match_ := selected site
    have usingOp : choice = transfer t op yes no contracts := by
      cases op <;> try exact (Except.ok.inj match_).symm
      case joinStart => exact (ordinary _ _ site).elim
      case call => cases raw
      case protocol => cases raw
      case choice => cases raw
    obtain ⟨_,step,u,move,eq,holds⟩ := transfer_step (contracts := contracts) tracks.current.slots (arity _ _ _ site) raw (y := yes) (z := no)
    rw [usingOp,step]
    refine ⟨_,move,?_⟩
    rw [eq]
    exact ⟨⟨tracks.current.name,rfl,holds⟩,tracks.stack⟩


theorem classified (accepted : Progress.certify (network p q contracts) = .ok ())
    (history : Progress.History (network p q contracts) w) (picked : w.actors.lookup who = some (.run t)) :
    observe p t contracts = .ok ((network p q contracts).head t) := by
  cases h : observe p t contracts with
  | ok => simp [network,h]
  | error why =>
    have impossible := history.classified accepted picked why
    exact (impossible (by simp [network,h])).elim

/-- The selected actor takes the interpreter's actual branch, with the
    same stack and the same identified values in the resulting slots. -/
def Represented (net : Progress.Network Thread) (w : Progress.World Thread) (who : Progress.Actor)
    (t : Thread) (env : Handles) : Reference.Machine.Next → Prop
  | .next f ks _ => ∃ u, Tracks env u f ks ∧ Progress.Step net w (Progress.update w who (.run u))
  | .stop (.returned ok slots) _ =>
    Matches env t.active.slots slots ∧ Progress.Step net w (Progress.update w who (.done ok t))
  | .stop (.fault _) _ => False

theorem represented (picked : w.actors.lookup who = some (.run t))
    (follows : Follows env t (net.head t) after) :
    Represented net w who t env after := by
  unfold Follows at follows
  split at follows
  · obtain ⟨next,mem,tracks⟩ := follows
    exact ⟨next,tracks,.localStep picked (by assumption) mem⟩
  · obtain ⟨rfl,tracks⟩ := follows
    exact ⟨tracks,.retire picked (by assumption)⟩
  · contradiction

theorem ordinary_step (accepted : Progress.certify (network p q contracts) = .ok ())
    (history : Progress.History (network p q contracts) w) (picked : w.actors.lookup who = some (.run t))
    (tracks : Tracks env t f stack) (present : p.procedure f.proc.decl.name = .ok f.proc)
    (local_ : f.proc.decl.nativeLeaf.isSome = false)
    (outside : ∀ y n, f.proc.code[f.pc]? ≠ some (.step .joinStart y n))
    (arity : ∀ op y n, f.proc.code[f.pc]? = some (.step op y n) → Shaped op f.slots)
    (ran : Reference.Machine.advance p policy f stack mem = .ok out) :
    Represented (network p q contracts) w who t env out :=
  represented picked (ordinary tracks present local_ outside arity (classified accepted history picked) ran)

theorem dispatch_step (accepted : Progress.certify (network p q contracts) = .ok ())
    (history : Progress.History (network p q contracts) w) (picked : w.actors.lookup who = some (.run t))
    (tracks : Tracks env t f stack) (present : p.procedure f.proc.decl.name = .ok f.proc)
    (local_ : f.proc.decl.nativeLeaf.isSome = false) (fork : f.proc.code[f.pc]? = some (.step .joinStart y n))
    (site : Parallel.site f.proc f.pc = .ok j) :
    ∃ a b, p.procedure j.left.name = .ok a ∧ p.procedure j.right.name = .ok b ∧
      let l := t.worker a j.left.slots j.leftPC
      let r := t.worker b j.right.slots j.rightYes
      Tracks env l (Reference.Machine.frame a ((j.left.slots.map fun i => f.slots[i]!).toArray)) [] ∧
      Tracks env r (Reference.Machine.frame b ((j.right.slots.map fun i => f.slots[i]!).toArray)) [] ∧
      Progress.Step (network p q contracts) w (Progress.spawn w who t l r) ∧
      Progress.Step (network p q contracts) w (Progress.update w who (.run (t.move j.unstarted))) := by
  have hit := classified accepted history picked
  rw [observed_at tracks.current present local_ fork] at hit
  simp only [instruction,tracks.current.pc,site] at hit
  obtain ⟨_,eq,next⟩ := Result.bind_ok hit
  cases Except.ok.inj eq
  obtain ⟨a,left,next⟩ := Result.bind_ok next
  obtain ⟨b,right,next⟩ := Result.bind_ok next
  have action := (Except.ok.inj next).symm
  exact ⟨a,b,Thread.resolved left,Thread.resolved right,
    ⟨Tracks.enter (tracks.current.slots.gather _) a,.empty⟩,
    ⟨Tracks.enter (tracks.current.slots.gather _) b,.empty⟩,
    .launch picked action,.refuse picked action⟩

theorem rejoin_step (pick : w.actors.lookup who = some (.join t))
    (left : w.actors.lookup (who ++ [true]) = some (.done a x))
    (right : w.actors.lookup (who ++ [false]) = some (.done b y))
    (found : p.procedure t.active.name = .ok caller) (gate : Parallel.site caller t.active.pc = .ok site) :
    Progress.Step (network p q contracts) w (Progress.resume w who (joined t site a x b y)) :=
  .rejoin pick left right (by simp [network,resume,found,gate,bind,Except.bind,pure,Except.pure])

end Vive.Core.Effects.Control
