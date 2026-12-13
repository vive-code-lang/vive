-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Tree
import Vive.Core.Reference.Refusal

namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation Task World)

/-- Byte permissions belong to the captured tokens. A dormant frame
    or subtree keeps all bytes addressed by the tokens it still holds. -/
def Retained (sizes : Widths) (args slots : Slots) (before after : Memory) : Prop :=
  ∃ row, Realizes args row slots ∧ Untouched sizes (tokens row) args before after

def Dormant (sizes : Widths) (args : Slots) (stack : List Machine.Continuation) (before after : Memory) :=
  ∀ k ∈ stack, Retained sizes args k.caller.slots before after

private theorem Keeps.retained (kept : Keeps input args slots) (h : Untouched sizes (tokens input) args m n) :
    Retained sizes args slots m n := by
  obtain ⟨row,seen,unchanged⟩ := kept
  exact ⟨row,seen,fun k here => h k (unchanged.1.mem_iff.mp here)⟩

private theorem Frames.dormant {c : Worker p q} (stack : Frames c policy args base f input k current start ks ss)
    (apart : Separated sizes base.grants args) (change : Confined (writes k.grants args) m n) : Dormant sizes args ks m n := by
  induction stack with
  | root => simp [Dormant]
  | call rest path state site found partition ret ih =>
    have parent := apart.child rest.rights
    have different := partition.2
    rw [tokens_append] at different
    have held := parent.others change (List.pairwise_append.mp different).2.2
    have before := ih (change.weaken fun _ _ hit => Inherits.child.writes hit)
    intro k pos
    rcases List.mem_cons.mp pos with rfl|member
    · exact ⟨_,state.vacate _,held⟩
    · exact before k member

/-- If a step changes memory, follow its path to an actual store. At
    every join on this path the other subtree and parked caller retain
    access to their original regions without interference. -/
inductive Access (sizes : Widths) (args : Slots) (m : Memory) : Task → Task → Memory → Prop
  | same : Access sizes args m before after m
  | write (site : a.frame.proc.code[a.frame.pc]? = some (.step op yes no)) (store : StoresTo op i width)
      (live : a.frame.slots[i]! = some (.byteView v)) (root : args[k]! = some (.byteView v))
      (only : Confined (covers (extent width v)) m n)
      (others : ∀ j ≠ k, Untouched sizes [j] args m n) (parked : Dormant sizes args a.stack m n) :
      Access sizes args m (.active a) (.active b) n
  | left (active : Access sizes args m l next n) (other : Retained sizes args (contents r) m n)
      (caller : Retained sizes args a.frame.slots m n) (outer : Dormant sizes args a.stack m n) :
      Access sizes args m (.joining a site cut l r) (.joining a site cut next r) n
  | right (active : Access sizes args m r next n) (other : Retained sizes args (contents l) m n)
      (caller : Retained sizes args a.frame.slots m n) (outer : Dormant sizes args a.stack m n) :
      Access sizes args m (.joining a site cut l r) (.joining a site cut l next) n

private theorem Mutation.access {a : Activation} (step : Mutation grant row args m op n)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op yes no))
    (seen : Realizes args row a.frame.slots) (parked : Dormant sizes args a.stack m n) (apart : Separated sizes grant args) :
    Access sizes args m (.active a) (.active b) n := by
  cases step with
  | refl => exact .same
  | @write i width j v n store target right view only =>
    have actual := seen.slot i
    rw [target] at actual
    obtain ⟨_,_,same⟩ := actual
    refine .write site store (same.trans view) view only ?_ parked
    intro k different t member other held r pos hit
    cases List.mem_singleton.mp member
    exact only.outside _ _ fun touched => apart _ _ v other (Ne.symm different) right view held r pos touched hit

def Responds (sizes : Widths) (policy : RunPolicy) (c : Worker p q) (base : Scope) (f : CheckedProc) (args input : Slots)
    (t : Task) (world : World) (action : Result (Task × World)) :=
  ∃ next v, action = .ok (next,v) ∧ Tree c policy args base f input next ∧
    Confined (writes base.grants args) world.memory v.memory ∧ Access sizes args world.memory t next v.memory

private theorem Cursor.progress {c : Worker p q} (here : Cursor c policy args base f input i a)
    (fit : Backed sizes args w.memory) (apart : Separated sizes base.grants args) :
    Responds sizes policy c base f args input (.active a) w (Scheduler.step p cfg policy tick w (.active a)) := by
  cases here with
  | @here k pc row current start stack saved slots banks seen frames live path =>
    let a : Activation := ⟨⟨current,pc,slots⟩,stack,noGrants,banks,saved⟩
    obtain ⟨xs,⟨kept,proc,ins,loc,_,atPC,action⟩,closed⟩ := c.closed _ seen
    cases Except.ok.inj (loc.symm.trans frames.found)
    dsimp only at atPC
    cases action with
    | @jump dst =>
      refine ⟨.active {a with frame := ⟨current,dst,slots⟩},w,?_,
        .running (.here (closed _ List.mem_cons_self) frames live (.jump path atPC)),.refl,.same⟩
      simp [a,Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,hit atPC,Machine.advance,atPC,bind,Except.bind,pure,Except.pure]
    | step rule =>
      obtain ⟨out,next,ran,edge,actual,effect⟩ := rule.sound (policy := policy) live fit
      obtain ⟨_,did⟩ := rule.runs (p := p) (cfg := cfg) (a := a) atPC ran
      have possible := Bool.or_eq_true_iff.mpr (runOp_outcome ran)
      have entered := closed _ (List.mem_filterMap.mpr ⟨_,edge,if_pos possible⟩)
      exact ⟨_,_,did,.running (.here entered frames actual (.op path atPC ran)),
        effect.confined.weaken (fun _ _ changed => frames.rights.writes changed),
        effect.access atPC live (frames.dormant apart effect.confined) (apart.child frames.rights)⟩
    | call callee cut partition =>
      obtain ⟨bs,v,did,same⟩ := enterCall (cfg := cfg) (policy := policy) (w := w)
        (slots := slots) (stack := stack) (banks := banks) (saved := saved) atPC (prepare_empty _ _) callee.found callee.plain cut
      have first := closed _ List.mem_cons_self
      refine ⟨_,v,did,.running (.here first
        (.call frames path live atPC callee.found partition ?_) ((live.gather _).enter (c.ready first callee.found)) .entry),?_,?_⟩
      · exact fun r member => closed _ (.tail _ (List.mem_map.mpr ⟨r,member,rfl⟩))
      · rw [same]; exact .refl
      · rw [same]; exact .same
    | @finish tag exits =>
      have replied := c.reply seen frames.found atPC
      cases frames with
      | root =>
        refine ⟨.returned (.returned tag slots) noGrants banks,w,?_,
          .done ⟨⟨_,replied,live,kept,exits⟩,_,path,atPC⟩,.refl,.same⟩
        simp [Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,hit atPC,Machine.advance,atPC,bind,Except.bind,pure,Except.pure]
      | @call _ caller _ ks ss old prior before _ _ actuals y n callee previous tail rest history state site found part ret =>
        obtain ⟨bs,did⟩ := ordinaryReturn (p := p) (cfg := cfg) (policy := policy) (w := w) (slots := slots)
          (parent := caller) (parked := moveArgs prior actuals) (i := old) (xs := actuals) (y := y) (n := n)
          (stack := ks) (banks := banks) (ret := previous) (tail := tail) (saved := ss) atPC
        have resumed := History.call history site (prepare_empty prior actuals) (procedure found) path atPC
        exact ⟨_,w,did,.running (.here (ret _ (replied rfl)) rest
          ((state.vacate actuals).restore actuals live) resumed),.refl,.same⟩
    | fork gate =>
      cases authorized : (policy.admitParallel || current.decl.body[pc]!.totalFork)
      · have actual := (ParallelReturn.site_calls _ _ _ gate.found).2.1
        have onward := closed _ (.tail _ (.tail _ List.mem_cons_self))
        let resumed : Activation := {a with frame := ⟨current,gate.site.unstarted,slots⟩}
        obtain ⟨refused,conditional⟩ := Bool.or_eq_false_iff.mp authorized
        refine ⟨.active resumed,w,?_,.running (.here onward frames live (rejected actual refused path)),.refl,.same⟩
        change current.code[pc]? = _ at actual
        simp [Scheduler.step,Scheduler.visit,Scheduler.active,hit actual,refused,conditional,resumed,a,pure,Except.pure]
      · obtain ⟨l,r,v,ran,same⟩ := launchAt (a := a) (cfg := cfg) (tick := tick) (w := w) (policy := policy)
          gate.found gate.left.found gate.right.found gate.cut rfl authorized
        have left := closed _ List.mem_cons_self
        have right := closed _ (.tail _ List.mem_cons_self)
        refine ⟨_,v,ran,.nested (.here seen frames live path) gate (serial_start gate.replay authorized) ?_
          (.running (.here left (.root gate.left.found) ((live.gather _).enter (c.ready left gate.left.found)) .entry))
          (.running (.here right (.root gate.right.found) ((live.gather _).enter (c.ready right gate.right.found)) .entry)),?_,?_⟩
        · intro x own y other
          exact closed _ (.tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨x,own,List.mem_map.mpr ⟨y,other,rfl⟩⟩))))
        · rw [same]; exact .refl
        · rw [same]; exact .same

/-- One actual step suffices for this proof. Recursion changes the stack
    height and a launch changes the tree depth. Neither needs a bound. -/
theorem Tree.step {c : Worker p q} (now : Tree c policy args base f input t)
    (fit : Backed sizes args w.memory) (apart : Separated sizes base.grants args) :
    Responds sizes policy c base f args input t w (Scheduler.step p cfg policy tick w t) := by
  induction now generalizing tick with
  | done ready => exact ⟨_,w,rfl,.done ready,.refl,.same⟩
  | running state => exact state.progress fit apart
  | @nested base f input i a l r cursor gate launch both left right il ir =>
    have noGrant : a.held = noGrants := by cases cursor; rfl
    have choice := choose (p := p) (cfg := cfg) (policy := policy) (tick := tick) (w := w)
      (fork := gate.site) noGrant left.ordinary right.ordinary
    generalize Scheduler.step p cfg policy tick w _ = result at choice ⊢
    cases cursor with | here seen frames live path =>
      have safe := apart.child frames.rights
      have parts := gate.partition.2
      simp only [tokens_append] at parts
      obtain ⟨siblings,_,caller⟩ := List.pairwise_append.mp parts
      have separate := (List.pairwise_append.mp siblings).2.2
      cases choice with
      | done lDone rDone =>
        subst l; subst r
        cases left with | done lhs =>
          cases right with | done rhs =>
            obtain ⟨a,hx,x,_⟩ := lhs.row
            obtain ⟨b,hy,y,_⟩ := rhs.row
            have resume := both _ (hx rfl) _ (hy rfl)
            have returned := completed gate.found launch path gate.left.found gate.right.found lhs.path rhs.path
            exact ⟨_,_,rfl,.running (.here resume frames (((live.vacate _).restore _ x).restore _ y) returned),.refl,.same⟩
      | runLeft =>
        obtain ⟨after,n,step,tree,change,locality⟩ := il (tick := tick/2) (safe.child Inherits.child)
        have parent := change.weaken (fun _ _ hit => Inherits.child.writes hit)
        have other := safe.others change separate
        have saved := safe.others change (fun i mem => caller i (List.mem_append.mpr (.inl mem)))
        exact ⟨_,n,by simp [step,bind,Except.bind,pure,Except.pure] <;> rfl,
          .nested (.here seen frames live path) gate launch both tree right,
          parent.weaken (fun _ _ hit => frames.rights.writes hit),
          .left locality (right.inventory.retained other) ⟨_,live.vacate _,saved⟩ (frames.dormant apart parent)⟩
      | runRight =>
        obtain ⟨after,n,step,tree,change,locality⟩ := ir (tick := tick/2) (safe.child Inherits.child)
        have parent := change.weaken (fun _ _ hit => Inherits.child.writes hit)
        have other := safe.others change (fun i mem j there => Ne.symm (separate j there i mem))
        have saved := safe.others change (fun i mem => caller i (List.mem_append.mpr (.inr mem)))
        exact ⟨_,n,by simp [step,bind,Except.bind,pure,Except.pure] <;> rfl,
          .nested (.here seen frames live path) gate launch both left tree,
          parent.weaken (fun _ _ hit => frames.rights.writes hit),
          .right locality (left.inventory.retained other) ⟨_,live.vacate _,saved⟩ (frames.dormant apart parent)⟩

end Vive.Core.Reference.Interleaving
