-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Siblings
import Vive.Core.Reference.Interleaving.Windows
import Vive.Core.CallEffects

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task)
open FrameOccupancy

/-- A pair of live input descriptors needs separation if the first
    one authorizes writes. Both extents use their declared element size. -/
def Incompatible (f : CheckedProc) (i : Nat) (g : CheckedProc) (j : Nat) :=
  Schedule.descriptor f i && editable f.decl i && Schedule.descriptor g j

def Divided (rs : List Record) (f : CheckedProc) (a : Slots) (g : CheckedProc) (b : Slots) (cross : Bool) :=
  ∀ (i j : Nat), (cross = true ∨ i ≠ j) → Incompatible f i g j → ∀ x y,
    a[i]! = some (.byteView x) → b[j]! = some (.byteView y) → ∀ r pos,
    covers (Objects.scale x (width rs f.decl i)) r pos → ¬covers (Objects.scale y (width rs g.decl j)) r pos

def ExclusiveArgs (rs : List Record) (q : CheckedProc) (args : Slots) :=
  Divided rs q args q args false

theorem Separate.entry (safe : Separate rs q args) : ExclusiveArgs rs q args := by
  intro i j ne views x y
  exact safe i j x y (ne.resolve_left Bool.false_ne_true) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp views).1).2

theorem ExclusiveArgs.preserves (safe : ExclusiveArgs rs q s) (same : SameSlots q s t) : ExclusiveArgs rs q t := by
  intro i j ne views x y a b
  obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp views
  rw [CallInventory.value_eq_join,same i (Bool.and_eq_true_iff.mp lhs).1,← CallInventory.value_eq_join] at a
  rw [CallInventory.value_eq_join,same j rhs,← CallInventory.value_eq_join] at b
  exact safe i j ne views x y a b

def Windows (xs : List Nat) (ws : List CallWindow) :=
  (∀ w ∈ ws, w.position < xs.length) ∧ (ws.map (·.position)).Nodup

instance (xs ws) : Decidable (Windows xs ws) := by unfold Windows; infer_instance

/-- Distinct inputs inherit the caller's separation. For a repeated
    actual, separation comes from the same preflight operands as Core. -/
def Division (rs : List Record) (q f : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (g : CheckedProc) (ys : List Nat) (vs : List CallWindow) (cross : Bool) :=
  ∀ (i : Fin xs.length) (j : Fin ys.length), (cross = true ∨ i.val ≠ j.val) → Incompatible f i g j →
    if xs[i] = ys[j] then width rs f.decl i = 1 ∧ width rs g.decl j = 1 ∧
      windowsApart (Entry.window ws i) (Entry.window vs j) = true
    else Incompatible q xs[i] q ys[j] = true ∧
      width rs f.decl i = width rs q.decl xs[i] ∧ width rs g.decl j = width rs q.decl ys[j]

instance (rs q f xs ws g ys vs cross) : Decidable (Division rs q f xs ws g ys vs cross) := by
  unfold Division; infer_instance

theorem Division.transfer (ok : Division rs q f xs ws g ys vs cross)
    (before : ExclusiveArgs rs q s) (l : Windows xs ws) (r : Windows ys vs)
    (first : prepareCall s xs ws = .ok (some (lhs,lp)))
    (last : prepareCall s ys vs = .ok (some (rhs,rp))) : Divided rs f lhs g rhs cross := by
  intro i j different needed x y a b region pos u v
  let k : Fin xs.length := ⟨i, by rw [←prepare_size first]; exact Ownership.inFrame a⟩
  let t : Fin ys.length := ⟨j, by rw [←prepare_size last]; exact Ownership.inFrame b⟩
  obtain ⟨_,xAt,xView⟩ := Entry.projected first l.1 l.2 k a
  obtain ⟨_,yAt,yView⟩ := Entry.projected last r.1 r.2 t b
  have rule := ok k t different needed
  by_cases same : xs[k] = ys[t]
  · rw [if_pos same] at rule
    rw [same,yAt] at xAt
    cases xAt
    rw [show width rs f.decl i = 1 from rule.1,Objects.bytes] at u
    rw [show width rs g.decl j = 1 from rule.2.1,Objects.bytes] at v
    exact xView.apart yView rule.2.2 u v
  · rw [if_neg same] at rule
    apply before _ _ (.inr same) rule.1 _ _ xAt yAt region pos
    · rw [←rule.2.1]
      exact Objects.narrowed xView.within.1 xView.within.2.1 xView.within.2.2 u
    · rw [←rule.2.2]
      exact Objects.narrowed yView.within.1 yView.within.2.1 yView.within.2.2 v

def Gates (rs : List Record) (q : CheckedProc) (gate : Parallel.Site) (left right : CheckedProc) : Prop :=
  Division rs q left gate.left.slots [] right gate.right.slots [] true ∧
  Division rs q right gate.right.slots [] left gate.left.slots [] true

instance (rs q gate l r) : Decidable (Gates rs q gate l r) := by unfold Gates; infer_instance

def Distributed (rs : List Record) (a : Activation) (gate : Parallel.Site) (l r : CheckedProc) :=
  let x := gather a.frame.slots gate.left
  let y := gather a.frame.slots gate.right
  Divided rs l x r y true ∧ Divided rs r y l x true

theorem Gates.split {a : Activation} (ok : Gates rs a.frame.proc gate l r)
    (before : ExclusiveArgs rs a.frame.proc a.frame.slots) : Distributed rs a gate l r := by
  have all (xs : List Nat) : Windows xs [] := by simp [Windows]
  exact ⟨ok.1.transfer before (all _) (all _) (prepare_empty _ _) (prepare_empty _ _),
    ok.2.transfer before (all _) (all _) (prepare_empty _ _) (prepare_empty _ _)⟩

private def partitionSite (p : Checked) (reaches : List String) (q : CheckedProc) (pc : Nat) : Bool :=
  match q.code[pc]? with
  | some (.step (.call name _ xs ws) ..) => (p.findProc? name).any fun child =>
      !reaches.contains child.decl.name || (reaches.contains q.decl.name && decide (Windows xs ws) &&
        decide (Division p.records q child xs ws child xs ws false))
  | some (.step .joinStart ..) => reaches.contains q.decl.name && (Parallel.site q pc).toOption.any fun gate =>
      (p.findProc? gate.left.name).any fun l => (p.findProc? gate.right.name).any fun r =>
        decide (Gates p.records q gate l r)
  | _ => true

private def dividedSites (p : Checked) (names reaches : List String) :=
  names.all fun name => (p.findProc? name).any fun q =>
    (List.range q.code.size).all (partitionSite p reaches q)

/-- Only callers that can dispatch workers need to propagate exclusivity.
    The reader independently checks closure on every concrete call edge. -/
structure Partitions (p : Checked) (names : List String) where
  reaches : List String
  closed : dividedSites p names reaches = true

def divide (c : Certificate source p name) : Except Failure (Partitions p c.frame.names) := do
  let bodies := c.frame.names.filterMap p.findProc?
  let seeds := (bodies.filter fun q => !(Parallel.gates q).isEmpty).map (·.decl.name)
  let edges := bodies.flatMap fun q => q.code.toList.filterMap fun
    | .step (.call child ..) .. => some (q.decl.name,child)
    | _ => none
  let reaches ← (dependents edges seeds).mapError fun why => ⟨name,none,why⟩
  if proof : dividedSites p c.frame.names reaches then return ⟨reaches,proof⟩
  for q in bodies do
    if let some pc := (List.range q.code.size).find? (fun i => !partitionSite p reaches q i) then
      let reason := match q.code[pc]! with
        | .step (.call child ..) .. => s!"cannot establish exclusive input windows for '{child}'"
        | _ => "sibling windows lack separate incoming sources"
      throw ⟨q.decl.name,some pc,reason⟩
  throw ⟨name,none,"unresolved dispatch ancestors"⟩

theorem Partitions.site {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (atPC : q.code[pc]? = some ins) : partitionSite p cert.reaches q pc := by
  obtain ⟨name,whereAt,resolved⟩ := known
  have member := List.all_eq_true.mp cert.closed name whereAt
  simp only [resolved,Option.any_some] at member
  exact List.all_eq_true.mp member pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atPC).1)

def Partitions.requires (plan : Partitions p names) (q : CheckedProc) (s : Slots) :=
  q.decl.name ∈ plan.reaches → ExclusiveArgs p.records q s

theorem Partitions.transfer {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (allowed : cert.requires q s) (atPC : q.code[pc]? = some (.step (.call name ts xs ws) yes no))
    (target : p.findProc? name = some child) (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    cert.requires child actual := by
  intro needed
  have h := cert.site known atPC
  simp only [partitionSite,atPC,target,Option.any_some,List.contains_iff_mem.mpr needed,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  exact h.2.transfer (allowed h.1.1) h.1.2 h.1.2 prepared prepared

theorem Partitions.split (cert : Partitions p names) (known : Registered p names a.frame.proc)
    (allowed : cert.requires a.frame.proc a.frame.slots)
    (dispatch : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (left : Machine.findProc p gate.left.name = .ok l) (right : Machine.findProc p gate.right.name = .ok r) :
    Distributed p.records a gate l r ∧
      cert.requires l (gather a.frame.slots gate.left) ∧ cert.requires r (gather a.frame.slots gate.right) := by
  obtain ⟨_,site,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls _ _ _ dispatch
  have cut := cert.site known site
  simp only [partitionSite,site,dispatch,Bool.and_eq_true,List.contains_iff_mem,Except.toOption,Option.any_some,
    found left,found right,decide_eq_true_eq] at cut
  exact ⟨cut.2.split (allowed cut.1),cert.transfer known allowed ls (found left) (prepare_empty _ _),
    cert.transfer known allowed rs (found right) (prepare_empty _ _)⟩

theorem Partitions.current (cert : Partitions p names) (input : Began source p names root args)
    (safe : Control p names) (kept : views p names) (allowed : cert.requires root args)
    (here : Current p policy root args f ks) : cert.requires f.proc f.slots := by
  have path {q start pc s} (body : Registered p names q) (before : cert.requires q start)
      (steps : Path p policy q start pc s) : cert.requires q s :=
    fun need => (before need).preserves (fun _ held => steps.descriptor safe kept body held)
  have stack {child s ks} (saved : Provider.SavedPath p policy (Supply p) root (entrySlots root args) child s ks) :
      cert.requires child s := by
    induction saved with
    | root => exact fun need => (allowed need).preserves (SameSlots.entry input.valid.arity)
    | @push proc _ _ pc slots name _ _ _ _ _ _ _ callee outer prior instr prepared found _ ih =>
      have registered := stays safe input.registered outer
      have target : p.findProc? name = some callee := Checked.findProc?_eq _ _ ▸ found
      have entered := input.prepare (f := ⟨proc,pc,slots⟩) ⟨_,outer,prior⟩ instr
        (show Machine.findProc p name = .ok callee by rw [Machine.findProc,target]) prepared
      have delegated := cert.transfer registered (path registered ih prior) instr target prepared
      exact fun need => (delegated need).preserves (SameSlots.entry entered.arity)
  obtain ⟨_,saved,hist⟩ := here
  exact path (stays safe input.registered saved) (stack saved) hist

private theorem liveDescriptor (typed : Composition.Inputs rs q.decl args)
    (edit : editable q.decl i) (value : args[i]! = some (.byteView u)) : Schedule.descriptor q i := by
  have bound := typed.arity ▸ Ownership.inFrame value
  have type : q.decl.args[i].ty.isExclusiveView := by
    simpa [editable,Proc.slots,List.getElem?_append,bound] using edit
  have live := typed.present i _ (getElem?_pos q.decl.args i bound)
  rw [←CallInventory.value_eq_join,value] at live
  simp only [Schedule.descriptor,getElem?_pos q.decl.args i bound,Option.any_some,←live,Option.isSome_some,Bool.true_and]
  cases e : q.decl.args[i].ty <;> simp_all [Ty.isExclusiveView,Ty.isTypedView,Ty.isMemoryView,Ty.isByteView]

/-- Includes all shared and writable byte and object windows. -/
def borrowed (rs : List Record) (q : CheckedProc) (args : Slots) (r pos : Nat) :=
  ∃ (i : Nat) (v : ByteView), (Schedule.descriptor q i ∨ editable q.decl i) ∧
    args[i]! = some (.byteView v) ∧ covers (Objects.scale v (width rs q.decl i)) r pos

theorem borrowed.writable (grant : offers rs q args r pos) : borrowed rs q args r pos := by
  obtain ⟨i,v,edit,touch⟩ := grant
  exact ⟨i,v,.inr edit,touch⟩

def Nonoverlap (rs : List Record) (q : CheckedProc) (args : Slots) (sibling : CheckedProc) (other : Slots) :=
  ∀ r i, borrowed rs sibling other r i → ¬offers rs q args r i

theorem Divided.nonoverlap (both : Divided rs q args other ys true)
    (typed : Composition.Inputs rs q.decl args) (peer : Composition.Inputs rs other.decl ys) : Nonoverlap rs q args other ys := by
  rintro r pos ⟨j,v,share,source,touch⟩ ⟨i,u,edit,write,hit⟩
  have a := liveDescriptor typed edit write
  have b := share.elim id (fun x => liveDescriptor peer x source)
  have crossed : Incompatible q i other j := by simp [Incompatible,a,edit,b]
  exact both i j (.inl rfl) crossed u v write source _ _ hit touch

def Isolated (rs : List Record) (a : Activation) (gate : Parallel.Site) (l r : CheckedProc) :=
  let x := gather a.frame.slots gate.left
  let y := gather a.frame.slots gate.right
  Nonoverlap rs l x r y ∧ Nonoverlap rs r y l x

theorem Forest.isolated (live : Forest source p names policy q args t)
    (plan : Partitions p names) (safe : Control p names) (views : views p names)
    (given : plan.requires q args) : AtGates p (Isolated p.records) t := by
  induction live with
  | active input here =>
    intro path a gate left right seen site lf rf
    cases path with
    | cons bit _ => cases bit <;> contradiction
    | nil =>
      cases seen
      have args := plan.current input safe views given here
      have cut := (plan.split (stays safe input.registered here.choose_spec.1) args site lf rf).1
      obtain ⟨l,r⟩ := input.dispatch safe here site lf rf
      exact ⟨cut.1.nonoverlap l.valid r.valid,cut.2.nonoverlap r.valid l.valid⟩
  | done =>
    intro path _ _ _ _ seen
    cases path with
    | nil => contradiction
    | cons bit _ => cases bit <;> contradiction
  | joining input here site _ lf rf _ _ l r =>
    have args := plan.current input safe views given here
    obtain ⟨_,la,ra⟩ := plan.split (stays safe input.registered here.choose_spec.1) args site lf rf
    intro path _ _ _ _ seen
    cases path with
    | nil => contradiction
    | cons bit tail =>
      cases bit
      · exact l la tail _ _ _ _ seen
      · exact r ra tail _ _ _ _ seen

/-- Separation is an entry premise only. The verified transfers and
    actual window preflight establish it at every recursive dispatch. -/
theorem separated {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (plan : Partitions p c.frame.names) (given : ExclusiveArgs p.records c.proc args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    BackedBy v.memory w.memory ∧ Granted p.records w.memory c.proc args t ∧
      Workers p w.memory (Isolated p.records) t := by
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact Forest.workers (.active input ⟨_,.root,.entry⟩) c.control grants answers (fun _ h => h)
    (Granted.start input grants) .active
    (fun _ own => own.isolated plan c.control (Bool.and_eq_true_iff.mp grants).1 (fun _ => given)) ran

theorem Granted.protectsSibling (scope : Granted p.records original q args t)
    (step : Event driver p cfg policy t w host u v after)
    (safe : Control p names) (ok : permissions p names) (present : BackedBy w.memory original)
    (live : Forest source p names policy f input t) (sibling : Nonoverlap p.records q args other ys)
    (actual : valid original view) (held : borrowed p.records other ys view.region pos) :
    v.memory.regions[view.region]!.data[pos]? = w.memory.regions[view.region]!.data[pos]? :=
  (scope.event step safe ok present live).2.2 view actual pos (sibling _ _ held)

/-- Different active workers cannot hold write permission for the
    same original byte, even when they are several dispatches apart. -/
theorem Workers.exclusive (tree : Workers p original (Isolated p.records) t) (valid : valid original v)
    (one : focus first t = some a) (two : focus second t = some b)
    (x : offers p.records a.frame.proc a.frame.slots v.region i)
    (y : offers p.records b.frame.proc b.frame.slots v.region i) : first = second := by
  induction tree generalizing first second with
  | active | done =>
    cases first with
    | cons bit _ => cases bit <;> contradiction
    | nil =>
      cases second with
      | cons bit _ => cases bit <;> contradiction
      | nil => rfl
  | fork _ _ _ _ divided _ _ l r _ _ il ir =>
    cases first <;> cases second <;> try contradiction
    rename_i a xs b ys
    cases a <;> cases b
    · rw [il one two]
    · exact (divided.1 _ _ (borrowed.writable (r.focused valid two y)) (l.focused valid one x)).elim
    · exact (divided.2 _ _ (borrowed.writable (l.focused valid two y)) (r.focused valid one x)).elim
    · rw [ir one two]

theorem stockSeparated {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (plan : Partitions p c.frame.names) (given : ExclusiveArgs p.records c.proc args)
    (ran : Schedule.run p cfg policy (Execution.start c.proc args banks) w ticks = .ok (t,v)) :
    Workers p w.memory (Isolated p.records) t := by
  have absent : Respondent p c.frame.names closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  exact (separated typed grants plan given absent (ordinarySchedule (host := ()) ran)).2.2

end Vive.Core.Reference.Interleaving.Hosted
