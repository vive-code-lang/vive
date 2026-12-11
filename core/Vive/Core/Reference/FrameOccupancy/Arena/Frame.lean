-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Certificate
import Vive.Core.Reference.FrameOccupancy.Arena.Other
import Vive.Core.Reference.FrameOccupancy.Execution
import Vive.Core.Reference.FrameOccupancy.ValuePath

namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition Machine

variable {c : Certificate src p entry} {q : CheckedProc} {f : Frame}

structure Point (p : Checked) (q : CheckedProc) (rows : Rows) (args : Slots) (pc : Nat) (s : Slots) : Prop where
  matched : Matches p.records args (factsAt p.records q.decl rows pc) s
  width : s.size = (state rows 0).size
  path : ValuePath p.records q (entrySlots q args) pc s

theorem Point.extend (point : Point p q rows args pc s) (step : RawStep q policy pc s dst t)
    (matched : Matches p.records args (factsAt p.records q.decl rows dst) t) (size : t.size = s.size) :
    Point p q rows args dst t :=
  ⟨matched,size.trans point.width,point.path.step step matched.valuesAt⟩

theorem Point.atSite (point : Point p q rows args pc s) (body : Body src p names q rows)
    (ins : q.code[pc]? = some op) : Rule p names q.decl (factsAt p.records q.decl rows) pc op :=
  (body.site pc op ins (point.matched.realizes.size_eq.trans point.width)).1

def FrameOK (c : Certificate src p entry) (args : Slots) (f : Frame) :=
  ∃ rows, Body src p c.names f.proc rows ∧ Point p f.proc rows args f.pc f.slots

theorem Certificate.enter (c : Certificate src p entry) (inside : name ∈ c.names)
    (found : p.findProc? name = some q) (local_ : q.decl.nativeLeaf.isNone)
    (input : Inputs p.records q.decl args) : FrameOK c args (frame q args) := by
  obtain ⟨_,body⟩ := c.bodies name inside _ found local_
  obtain ⟨_,init,start⟩ := body.start
  have seen := (Matches.initial input
    (FrameOccupancy.entry q args init input.arity input.present input.bytes body.declared)).weaken start
  exact ⟨_,body,seen,seen.realizes.size_eq.symm,.start seen.valuesAt⟩

theorem FrameOK.realizes (here : FrameOK c args f) :
    ∃ rows, Check.flowStates src f.proc.decl f.proc.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
      FrameOccupancy.Realizes (state rows f.pc) f.slots ∧
      Matches p.records args (factsAt p.records f.proc.decl rows f.pc) f.slots := by
  obtain ⟨_,body,seen,_⟩ := here
  exact ⟨_,body.flow,seen.realizes,seen⟩

theorem FrameOK.jump (here : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.jump dst)) :
    FrameOK c args {f with pc := dst} := by
  obtain ⟨_,body,point⟩ := here
  exact ⟨_,body,point.extend (policy := {}) (.jump site) (point.matched.weaken (point.atSite body site).1) rfl⟩

theorem FrameOK.exit (here : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.ret ok)) :
    Outputs p.records f.proc.decl args ok f.slots := by
  obtain ⟨_,body,point⟩ := here
  exact point.matched.weaken (point.atSite body site).1

theorem FrameOK.refused (here : FrameOK c args f)
    (site : f.proc.code[f.pc]? = some (.step (.call n ts xs ws) yes no))
    (pre : prepareCall f.slots xs ws = .ok none) : FrameOK c args {f with pc := no} := by
  obtain ⟨_,body,point⟩ := here
  cases (point.atSite body site).1 with
  | op computed => cases computed
  | call _ _ _ bad _ _ _ =>
    cases ws
    · rw [prepare_empty] at pre; cases pre
    · exact ⟨_,body,point.extend (policy := {}) (.windowRefused site) (point.matched.weaken (bad rfl)) rfl⟩

def resumed (f : Frame) (xs : List Nat) (parents : List (Nat × ByteView)) (yes no : Nat)
    (ok : Bool) (returned : Slots) : Frame :=
  {f with pc := if ok then yes else no, slots := restoreArgs (moveArgs f.slots xs) xs (restoreParents parents returned)}

theorem FrameOK.called (here : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.step (.call n ts xs ws) yes no))
    (found : findProc p n = .ok child) (pre : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    n ∈ c.names ∧ Capture p.records child.decl f.slots xs actual parents ∧
    ∀ ok returned, (.ret ok ∈ child.code ∨ child.decl.nativeLeaf.isSome) →
      Outputs p.records child.decl actual ok returned → FrameOK c args (resumed f xs parents yes no ok returned) := by
  obtain ⟨_,body,point⟩ := here
  obtain ⟨rule,safe⟩ := point.atSite body site
  have name_ : n ∈ c.names := by
    cases rule with
    | op computed => cases computed
    | call member => exact member
  refine ⟨name_,rule.capture point.matched safe found pre,?_⟩
  intro ok values branch output
  have same := rule.resumed point.matched found pre output branch
  refine ⟨_,body,point.extend (policy := {}) (.call site ok _) ?_ ?_⟩
  · simpa only [resumed,apply_ite] using same
  · simp only [resumed,restoreArgs_size,moveArgs_size]

theorem edge {c : Facts} (observed : Edges.observed rs args out edges)
    (yes : Refines edges.yes a) (no : ∀ b ∈ edges.no, Refines b c) :
    Matches rs args (if out.ok then a else c) out.slots := by
  unfold Edges.observed at observed
  split at observed
  · simp only [*,↓reduceIte]; exact observed.weaken yes
  · obtain ⟨b,found,after⟩ := observed
    simp only [*,↓reduceIte]; exact after.weaken (no b found)

def Requires (tags : Tags) (f : Frame) (m : Memory) :=
  ∀ op y z, f.proc.code[f.pc]? = some (.step (.destination op) y z) →
    Access tags (element f.proc.decl op) f.slots m op

theorem FrameOK.operation (here : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.step op y z))
    (world : Valid p.records tags m) (access : Requires tags f m) (enough : Asset.capacity.frame f.slots ≤ m.held)
    (ran : runOp policy f.slots m op = .ok out) :
    FrameOK c args {f with pc := if out.ok then y else z, slots := out.slots} ∧ Valid p.records tags out.mem ∧
    Step f.slots m out := by
  obtain ⟨rows,body,point⟩ := here
  have known := point.atSite body site
  have arrive {edges : Edges} (effect : edges.observed p.records args out)
      (yes : Refines edges.yes (factsAt p.records f.proc.decl rows y))
      (no : ∀ b ∈ edges.no, Refines b (factsAt p.records f.proc.decl rows z)) :
      FrameOK c args {f with pc := if out.ok then y else z, slots := out.slots} :=
    ⟨rows,body,point.extend (.op site ran) (by simpa only [apply_ite] using edge effect yes no) (run_size ran)⟩
  unfold Rule at known
  split at known
  · rename_i eq
    cases eq
    obtain ⟨typed,yes,no⟩ := known
    obtain ⟨inputs,after,balanced⟩ := transfer point.matched typed world (access _ _ _ site) ran
    exact ⟨arrive inputs yes no,after,balanced⟩
  · rename_i ordinary_
    have unchanged := ordinary (fun _ same => ordinary_ _ y z (by rw [same])) ran
    obtain ⟨rule,safe⟩ := known
    cases rule with
    | call => cases ran
    | op computed yes no =>
      exact ⟨arrive (primitive_sound point.matched ran computed) yes no,world.keep unchanged,
        Balance.lift (primitive_balance point.matched safe enough ran computed) unchanged⟩

inductive Saved (c : Certificate src p entry) (root : CheckedProc) (inputs : Slots) :
    CheckedProc → Slots → List Continuation → Prop where
  | empty : Saved c root inputs root inputs []
  | push (outer : Saved c root inputs parent.proc args stack) (before : FrameOK c args parent)
      (cap : Capture p.records child.decl parent.slots xs actual parents)
      (resume : ∀ ok returned, (.ret ok ∈ child.code ∨ child.decl.nativeLeaf.isSome) →
        Outputs p.records child.decl actual ok returned → FrameOK c args (resumed parent xs parents y z ok returned)) :
      Saved c root inputs child actual (⟨{parent with slots := moveArgs parent.slots xs},xs,parents,y,z⟩::stack)

def Current (c : Certificate src p entry) (root : CheckedProc) (inputs : Slots)
    (f : Frame) (ks : List Continuation) :=
  ∃ args, FrameOK c args f ∧ Saved c root inputs f.proc args ks

def Exit (p : Checked) (root : CheckedProc) (inputs : Slots) (ok : Bool) (values : Slots) :=
  .ret ok ∈ root.code ∧ Outputs p.records root.decl inputs ok values

def Ready (c : Certificate src p entry) (root : CheckedProc) (inputs : Slots) : Next → Prop
  | .next f ks _ => Current c root inputs f ks
  | .stop (.returned ok slots) _ => Exit p root inputs ok slots
  | .stop (.fault _) _ => True

theorem Certificate.start (c : Certificate src p entry) (typed : Inputs p.records c.root.decl args) :
    Current c c.root args (frame c.root args) [] :=
  ⟨_,c.enter c.included c.resolved c.local_ typed,.empty⟩

theorem same (h : ∀ a, s a = t a) : Balance s m t m := Balance.lift (Ownership.same h) ⟨rfl,rfl⟩

theorem Current.advance (current : Current c q input f stack) (world : Valid p.records tags m)
    (access : Requires tags f m) (funds : assets f stack .capacity ≤ m.held)
    (ran : Machine.advance p policy f stack m = .ok next) :
    Ready c q input next ∧ Valid p.records tags (memory next) ∧ Balance (assets f stack) m (remaining next) (memory next) := by
  obtain ⟨args,here,saved⟩ := current
  cases InstructionStep.observed ran with
  | @fault why after site =>
    have kept : Unchanged m after := by
      obtain ⟨entries,valid⟩ := Destruction.stack_accounts (f :: stack.map Continuation.caller)
      obtain ⟨_,done⟩ := Destruction.fault_inventory p policy f stack m site valid
      cases Except.ok.inj (ran.symm.trans done)
      exact ⟨rfl,rfl⟩
    exact ⟨trivial,world.keep kept,Balance.lift (fault site funds ran) kept⟩
  | jump site => exact ⟨⟨args,here.jump site,saved⟩,world,same (fun _ => rfl)⟩
  | refused site pre => exact ⟨⟨args,here.refused site pre,saved⟩,world,same (fun _ => rfl)⟩
  | op site run =>
    obtain ⟨step,valid,balance⟩ := here.operation site world access (by unfold assets at funds; omega) run
    have extended := Balance.extend balance (fun a => weight (fun k => a.frame k.caller.slots) stack)
    exact ⟨⟨args,step,saved⟩,valid,extended⟩
  | @call n _ _ _ _ _ _ _ child site prepared lookup local_ =>
    have target : findProc p n = .ok child := by simp [findProc,Checked.findProc?_eq,lookup]
    obtain ⟨member,capture,back⟩ := here.called site target prepared
    have start := c.enter member (by simpa using lookup) (by simpa using local_) capture.typed
    refine ⟨⟨_,start,.push saved here capture back⟩,world,same ?_⟩
    intro a
    have split := capture.entered a
    simp only [remaining,assets,weight.cons,frame,Asset.entry]
    omega
  | ret site =>
    have delivered := here.exit site
    have member := Array.mem_of_getElem? site
    obtain ⟨_,_,_⟩ := f
    cases saved with
    | empty => exact ⟨⟨member,delivered⟩,world,same (fun _ => rfl)⟩
    | push prev _ cap back =>
      refine ⟨⟨_,back _ _ (.inl member) delivered,prev⟩,world,same ?_⟩
      intro a
      have returned := cap.returned a delivered
      dsimp only at returned
      simp only [remaining,assets,weight.cons]
      omega

end Vive.Core.Reference.Ownership.Arena
