-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Backing

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

def capture (rs : List Record) (v : ByteView) (q : CheckedProc) (args : Slots) : Watch rs :=
  ⟨v,offers rs q args v.region⟩

/-- Keep the grant made to this particular worker at dispatch. It
    applies to every one of its nested activations, even while its
    sibling edits another part of the same backing. -/
def Granted (rs : List Record) (original : Memory) (q : CheckedProc) (args : Slots) (t : Task) :=
  ∀ v, valid original v → let k := capture rs v q args; Shield k (k.returns q args) t

def BackedBy (m original : Memory) := ∀ v, valid original v → valid m v

theorem Granted.start (member : Registered p names q) (typed : Composition.Inputs p.records q.decl args)
    (ok : permissions p names) :
    Granted p.records m q args (.active {frame := Machine.frame q args,held := capabilities,banks}) :=
  fun _ _ => .active (startShield typed.arity (has_rights ok member) (fun _ h => h))

private theorem Shield.focused {k : Watch rs} (bound : Shield k post t) (active : focus path t = some a) :
    k.keeps a.frame.proc a.frame.slots := by
  induction bound generalizing path with
  | active now =>
    cases path with
    | nil => cases active; exact now.current
    | cons bit _ => cases bit <;> contradiction
  | done =>
    cases path with
    | nil => contradiction
    | cons bit _ => cases bit <;> contradiction
  | fork _ _ _ l r =>
    cases path <;> try contradiction
    rename_i side tail
    cases side <;> first | exact l active | exact r active

theorem Granted.focused (scope : Granted rs original q args t) (known : valid original v)
    (active : focus path t = some a) (used : offers rs a.frame.proc a.frame.slots v.region i) :
    offers rs q args v.region i := by
  obtain ⟨j,w,edit,value,inside⟩ := used
  exact ((scope v known).focused active j w value).1 edit i inside

/-- The selected worker's edit is independent of bytes outside its
    own captured windows. This applies even if a sibling holds a
    different writable window of the same original region. -/
theorem Granted.event (scope : Granted p.records original q args t)
    (action : Event driver p cfg policy t w host next u after)
    (checked : Control p names mode) (ok : permissions p names) (present : BackedBy w.memory original)
    (live : Visits source p names policy f input t) :
    Granted p.records original q args next ∧ BackedBy u.memory original ∧
      ∀ v, valid original v → ∀ i, ¬offers p.records q args v.region i →
        u.memory.regions[v.region]!.data[i]? = w.memory.regions[v.region]!.data[i]? := by
  have step v valid := action.shielded checked ok live (scope v valid) (present v valid)
  exact ⟨fun v h => (step v h).1,fun v h => (step v h).2.1,fun v h => (step v h).2.2⟩

abbrev GateLaw := Activation → Parallel.Site → CheckedProc → CheckedProc → Prop

def AtGates (p : Checked) (law : GateLaw) (t : Task) :=
  ∀ path a gate left right, focus path t = some a → Parallel.site a.frame.proc a.frame.pc = .ok gate →
    Machine.findProc p gate.left.name = .ok left → Machine.findProc p gate.right.name = .ok right → law a gate left right

/-- A suspended caller retains both original argument lists in the
    proof, although its runtime slots have already been vacated. -/
inductive Workers (p : Checked) (original : Memory) (law : GateLaw) : Task → Prop where
  | active : Workers p original law (.active a)
  | done : Workers p original law (.returned stop capabilities banks)
  | fork (saved : parked = suspend a gate) (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
      (lf : Machine.findProc p gate.left.name = .ok left)
      (rf : Machine.findProc p gate.right.name = .ok right)
      (split : law a gate left right)
      (la : Delegates p.records a.frame.proc.decl left gate.left.slots)
      (ra : Delegates p.records a.frame.proc.decl right gate.right.slots)
      (lg : Granted p.records original left (gather a.frame.slots gate.left) l)
      (rg : Granted p.records original right (gather a.frame.slots gate.right) r)
      (ls : Workers p original law l) (rs : Workers p original law r) :
      Workers p original law (.joining parked gate cut l r)

private theorem Action.workers (change : Action p policy m t u n)
    (ok : permissions p names) (live : Visits source p names policy q input t)
    (branches : Workers p original law t) (facts : AtGates p law t) : Workers p original law u := by
  cases change with
  | same => exact branches
  | advance | denied | scheduled | joined => exact .active
  | stop => exact .done
  | launch site lf rf =>
    cases live with | active before =>
      obtain ⟨l,r⟩ := before.site.dispatch site lf rf
      have parent := before.site.known
      obtain ⟨_,_,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
      exact .fork rfl site lf rf (facts [] _ _ _ _ rfl site lf rf) (callRights ok parent ls lf) (callRights ok parent rs rf)
        (Granted.start l.1 l.2 ok) (Granted.start r.1 r.2 ok) .active .active

theorem Event.workers (step : Event driver p cfg policy t w host u v after)
    (checked : Control p names mode) (ok : permissions p names) (present : BackedBy w.memory original)
    (live : Visits source p names policy q input t) (branches : Workers p original law t) (facts : AtGates p law t) :
    Workers p original law u := by
  induction step generalizing q input with
  | ordinary _ change => exact change.workers ok live branches facts
  | wait | call => exact .active
  | left step ih =>
    cases live with | joining _ _ _ _ left _ =>
      cases branches with | fork saved site lf rf split la ra lg rg ls rs =>
        exact .fork saved site lf rf split la ra (lg.event step checked ok present left).1 rg (ih present left ls (fun path => facts (false :: path))) rs
  | right step ih =>
    cases live with | joining _ _ _ _ _ right =>
      cases branches with | fork saved site lf rf split la ra lg rg ls rs =>
        exact .fork saved site lf rf split la ra lg (rg.event step checked ok present right).1 ls (ih present right rs (fun path => facts (true :: path)))

/-- Keep both the incoming grants and each child's independent state. -/
def Captures (p : Checked) (original : Memory) (law : GateLaw) (q : CheckedProc)
    (args : Slots) (t : Task) (m : Memory) :=
  BackedBy m original ∧ Granted p.records original q args t ∧ Workers p original law t

theorem Captures.start (member : Registered p names q) (typed : Composition.Inputs p.records q.decl args)
    (ok : permissions p names) : Captures p m law q args (Execution.start q args banks) m :=
  ⟨fun _ h => h,Granted.start member typed ok,.active⟩

theorem Captures.step (before : Captures p original law q args t w.memory)
    (event : Event driver p cfg policy t w host next v after) (safe : Control p names mode) (ok : permissions p names)
    (visited : Visits source p names policy q args t) (facts : AtGates p law t) :
    Captures p original law q args next v.memory := by
  obtain ⟨grant,preserved,_⟩ := before.2.1.event event safe ok before.1 visited
  exact ⟨preserved,grant,event.workers safe ok before.1 visited before.2.2 facts⟩

theorem Forest.workers {w : World} (live : Forest source p names policy q args t)
    (safe : Control p names) (ok : permissions p names) (answers : Respondent p names driver)
    (before : Captures p original law q args t w.memory)
    (facts : ∀ t, Visits source p names policy q args t → AtGates p law t)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (next,v,after)) :
    Captures p original law q args next v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact before
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    obtain ⟨state,event⟩ := live.step safe answers one
    have visit := live.visits safe
    exact ih state (before.step event safe ok visit (facts t visit)) rest

theorem workers {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Captures p w.memory (fun _ _ _ _ => True) c.proc args t v.memory := by
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact Forest.workers (.active input ⟨_,.root,.entry⟩) c.control grants answers
    (Captures.start input.registered typed grants) (by intros; unfold AtGates; intros; trivial) ran

/-- A sibling can own a disjoint slice of a region, or both siblings
    can read the same bytes. Only writes need separation. -/
def Reserved (rs : List Record) (caller : Proc) (s : Slots) (arm : Parallel.Arm) (view : ByteView) :=
  ∀ j ∈ arm.slots, ∀ u, editable caller j → s[j]! = some (.byteView u) →
    ∀ i, covers view view.region i → ¬covers (Objects.scale u (width rs caller j)) view.region i

theorem Separate.reserved {arm : Parallel.Arm} (apart : Separate rs q args)
    (other : j ∉ arm.slots) (value : args[j]! = some (.byteView v)) :
    Reserved rs q.decl args arm (Objects.scale v (width rs q.decl j)) := by
  intro k member u mutable read i inside written
  exact apart k j u v (fun eq => other (eq ▸ member)) mutable read value _ _ written inside

theorem Reserved.excludes {arm : Parallel.Arm} (safe : Reserved rs parent slots arm v)
    (via : Delegates rs parent child arm.slots) (inside : covers v v.region pos) :
    ¬offers rs child (gather slots arm) v.region pos := by
  rintro ⟨i,u,mutable,received,hit⟩
  have bound := Ownership.inFrame received
  simp only [gather,List.size_toArray,List.length_map] at bound
  obtain ⟨grant,equal⟩ := via (arm.slots[i],i) (List.mem_zipIdx_iff_getElem?.mpr (getElem?_pos arm.slots i bound)) mutable
  have original : slots[arm.slots[i]]! = some (.byteView u) := by simpa [gather,bound] using received
  apply safe _ (List.getElem_mem bound) _ grant original pos inside
  dsimp only at equal
  rw [equal]; exact hit

theorem Granted.sibling {arm : Parallel.Arm} (scope : Granted p.records original q (gather slots arm) t)
    (step : Event driver p cfg policy t w host u v after)
    (safe : Control p names) (ok : permissions p names) (present : BackedBy w.memory original)
    (live : Visits source p names policy f input t) (via : Delegates p.records parent q arm.slots)
    (protectedView : valid original view) (sibling : Reserved p.records parent slots arm view) :
    valid v.memory view ∧ ∀ pos, covers view view.region pos →
      v.memory.regions[view.region]!.data[pos]? = w.memory.regions[view.region]!.data[pos]? := by
  obtain ⟨_,valid,kept⟩ := scope.event step safe ok present live
  exact ⟨valid _ protectedView,fun i h => kept _ protectedView i (sibling.excludes via h)⟩

private theorem Watch.tighten {k : Watch rs} (safe : k.keeps f s) :
    (capture rs k.view f s).keeps f s :=
  fun i w read => ⟨fun permission _ inside => ⟨i,w,permission,read,inside⟩,(safe i w read).2⟩

def WritesByte (p : Checked) (policy : RunPolicy) (a : Activation) (m n : Memory) (r : ByteRegion) (pos : Nat) :=
  offers p.records a.frame.proc a.frame.slots r pos ∧ ∃ op yes no e,
    a.frame.proc.code[a.frame.pc]? = some (.step op yes no) ∧
    runOp policy a.frame.slots m op = .ok e ∧ e.mem = n

private theorem ordinaryWriter {p : Checked} {k : Watch p.records} {a : Activation}
    (here : Site source p names a.frame)
    (held : k.keeps a.frame.proc a.frame.slots) (live : valid m k.view)
    (safe : Control p names) (rights : permissions p names)
    (ran : Machine.advance p policy a.frame a.stack m = .ok next)
    (changed : (Ownership.memory next).regions[k.view.region]!.data[pos]? ≠ m.regions[k.view.region]!.data[pos]?) :
    WritesByte p policy a m (Ownership.memory next) k.view.region pos := by
  have atSite := here.known
  cases InstructionStep.observed ran with
  | jump | refused | call => exact (changed rfl).elim
  | ret => cases ks : a.stack <;> simp [Ownership.memory,ks] at changed
  | fault site =>
    rcases ((safe.body atSite).instruction site).2.2 with h|h <;> contradiction
  | op site raw =>
    obtain ⟨_,_,_,_,_,values⟩ := here.typed
    have e := Watch.ordinary rights atSite site raw (Watch.tighten held) live
      (fun _ _ actual => values.typedSlot actual)
    refine ⟨?_,_,_,_,_,site,raw,rfl⟩
    apply Classical.byContradiction; intro no
    exact changed (e.1.2 pos no)

private theorem Action.writer {p : Checked} {k : Watch p.records} (step : Action p policy m t next n)
    (safe : Control p names) (rights : permissions p names) (live : Visits source p names policy q args t)
    (scope : Shield k post t) (valid : valid m k.view)
    (changed : n.regions[k.view.region]!.data[pos]? ≠ m.regions[k.view.region]!.data[pos]?) :
    ∃ a, t = .active a ∧ WritesByte p policy a m n k.view.region pos := by
  cases step with
  | same | denied | launch | joined => exact (changed rfl).elim
  | scheduled _ _ update _ => rw [update.backing.1] at changed; exact (changed rfl).elim
  | advance ran | stop ran =>
    cases live with | active here =>
      cases scope with | active held =>
        exact ⟨_,rfl,ordinaryWriter here.site held.current valid safe rights ran changed⟩

/-- Every changed byte of an original region has an active writer.
    The path descends through the actual worker tree to its instruction
    or the received native reply. Suspended callers never supply writes. -/
theorem Event.writer {p : Checked} {k : Watch p.records} (e : Event driver p cfg policy t w host u v next)
    (safe : Control p names) (rights : permissions p names) (live : Visits source p names policy q args t)
    (scope : Shield k post t) (valid : valid w.memory k.view)
    (changed : v.memory.regions[k.view.region]!.data[pos]? ≠ w.memory.regions[k.view.region]!.data[pos]?) :
    ∃ path a, focus path t = some a ∧ offers p.records a.frame.proc a.frame.slots k.view.region pos ∧
      (WritesByte p policy a w.memory v.memory k.view.region pos ∨
        ∃ (request : Request p a) (out : Effect), Receipt driver request w.memory host out next ∧ out.mem = v.memory) := by
  induction e generalizing q args post with
  | ordinary _ one =>
    obtain ⟨worker,rfl,wrote⟩ := one.writer safe rights live scope valid changed
    exact ⟨[],worker,rfl,wrote.1,.inl wrote⟩
  | wait => exact (changed rfl).elim
  | call reply =>
    cases live with | active here =>
      cases scope with | active held =>
        have registered := here.site.known
        have range := Watch.provider reply safe rights registered (Watch.tighten held.current) valid
        refine ⟨[],_,rfl,?_,.inr ⟨_,_,reply,rfl⟩⟩
        apply Classical.byContradiction; intro no
        exact changed (range.1.2 pos no)
  | left _ ih =>
    cases live with | joining _ _ _ _ left _ =>
      cases scope with | fork l _ _ =>
        obtain ⟨path,a,found,access⟩ := ih left l valid changed
        exact ⟨false :: path,a,found,access⟩
  | right _ ih =>
    cases live with | joining _ _ _ _ _ right =>
      cases scope with | fork _ r _ =>
        obtain ⟨path,a,found,access⟩ := ih right r valid changed
        exact ⟨true :: path,a,found,access⟩

/-- Read the writer from the next successful scheduler step after any
    finite prefix. It carries both a current and an original grant. -/
theorem selectedWriter {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,state))
    (chosen : step driver p cfg policy tick (v,state) t allow = .ok (u,z,next))
    (known : valid w.memory view)
    (changed : z.memory.regions[view.region]!.data[pos]? ≠ v.memory.regions[view.region]!.data[pos]?) :
    offers p.records c.proc args view.region pos ∧
      ∃ path a, focus path t = some a ∧ offers p.records a.frame.proc a.frame.slots view.region pos ∧
        (WritesByte p policy a v.memory z.memory view.region pos ∨
          ∃ (r : Request p a) (out : Effect), Receipt driver r v.memory state out next ∧ out.mem = z.memory) := by
  have live := (prefixes typed answers ran).1
  have e := (live.step c.control answers chosen).2
  obtain ⟨backed,root,_⟩ := workers typed grants answers ran
  obtain ⟨path,a,active,allowed,effect⟩ := e.writer c.control grants (live.visits c.control) (root _ known) (backed _ known) changed
  exact ⟨root.focused known active allowed,path,a,active,allowed,effect⟩

end Vive.Core.Reference.Interleaving.Hosted
