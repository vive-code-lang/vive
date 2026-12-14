-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Siblings
import Vive.Core.Reference.Interleaving.Partitions

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task)
open FrameOccupancy

def Divided (rs : List Record) (f : CheckedProc) (a : Slots) (g : CheckedProc) (b : Slots) (cross : Bool) :=
  ∀ (i j : Nat), (cross = true ∨ i ≠ j) → Incompatible f i g j → ∀ x y,
    a[i]! = some (.byteView x) → b[j]! = some (.byteView y) → ∀ r pos,
    covers (x.extent (width rs f.decl i)) r pos → ¬covers (y.extent (width rs g.decl j)) r pos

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

private theorem ExclusiveArgs.roots (before : ExclusiveArgs rs q s) : (Roots.inputs rs q).sound s := by
  intro a b ne rule x y l r
  simp only [Roots.inputs,Bool.and_eq_true,beq_iff_eq] at rule
  rw [rule.1.2,rule.2]
  exact before _ _ (.inr ne) rule.1.1 _ _ l r

private theorem Known.roots (known : Known facts s) (before : ExclusiveArgs rs q s) :
    (Roots.available rs q facts).sound s := by
  intro a b ne rule x y l r
  rcases Bool.or_eq_true_iff.mp rule with inputs | local_
  · exact before.roots _ _ ne inputs _ _ l r
  rcases Bool.or_eq_true_iff.mp local_ with issued | parents
  · exact fun rgn pos u v => known.pair issued rgn pos ⟨x,l,u⟩ ⟨y,r,v⟩
  obtain ⟨different,distinct⟩ := Bool.and_eq_true_iff.mp parents
  intro rgn pos u v
  obtain ⟨_,left,h⟩ := WindowFact.covered (key := ⟨a.slot,a.size⟩) known ⟨x,l,u⟩
  obtain ⟨_,right,j⟩ := WindowFact.covered (key := ⟨b.slot,b.size⟩) known ⟨y,r,v⟩
  exact before.roots _ _ (bne_iff_ne.mp different) distinct _ _ left right rgn pos h j

private def Received (row : InputRanges n) (rs : List Record) (q : CheckedProc) (s args : Slots) :=
  args.size = n ∧ ∀ (i : Fin n) src, row i = some src → ∀ x r pos, args[i.val]! = some (.byteView x) →
    covers (x.extent (width rs q.decl i)) r pos → src.hit s r pos

private theorem Division.transfer (ok : Division roots f xs g ys cross)
    (before : Roots.sound roots s) (first : Received xs rs f s lhs) (last : Received ys rs g s rhs) :
    Divided rs f lhs g rhs cross := by
  intro i j different needed x y a b region pos u v
  let k := Fin.mk i (first.1 ▸ Ownership.inFrame a)
  let t := Fin.mk j (last.1 ▸ Ownership.inFrame b)
  have pair := ok k t different needed
  cases l : xs k <;> simp only [l,Option.any_none,Option.any_some,Bool.false_eq_true] at pair
  cases r : ys t <;> simp only [r,Option.any_none,Option.any_some,Bool.false_eq_true,decide_eq_true_eq] at pair
  exact pair.excludes before (first.2 k _ l x region pos a u) (last.2 t _ r y region pos b v)

private theorem receivedCall (windowed : Windows xs ws) (prep : prepareCall s xs ws = .ok (some (args,parents))) :
    Received (callRanges rs f xs ws) rs f s args := by
  refine ⟨prepare_size prep,?_⟩
  intro i src chosen x region pos value touch
  cases chosen
  obtain ⟨root,source,portion⟩ := Entry.projected prep windowed.1 windowed.2 i value
  exact ⟨root,x,source,portion,touch,_,True.intro,touch⟩

def Distributed (rs : List Record) (a : Activation) (gate : Parallel.Site) (l r : CheckedProc) :=
  let x := gather a.frame.slots gate.left
  let y := gather a.frame.slots gate.right
  Divided rs l x r y true ∧ Divided rs r y l x true

private theorem Carrier.supplies.gather (supplied : Carrier.supplies source s t) :
    Received (source.worker rs f arm) rs f s (gather t arm) := by
  refine ⟨by simp [Interleaving.gather],?_⟩
  intro i src chosen x region pos value touch
  exact supplied _ _ _ chosen _ _ _ ((gather_at t arm i).symm.trans value) touch

private theorem Gates.split (ok : Gates source rs roots gate l r)
    (before : Roots.sound roots s) (supply : source.supplies s a.frame.slots) :
    Distributed rs a gate l r :=
  ⟨ok.1.transfer before supply.gather supply.gather,ok.2.transfer before supply.gather supply.gather⟩

private theorem IncomingSlots.supplies (inputs : IncomingSlots p q t) (same : SameSlots q s t) :
    (incoming p q).supplies s t := by
  intro slot n src chosen v region pos seen touch
  obtain ⟨i,hit,rfl⟩ := Option.map_eq_some.mp chosen
  obtain ⟨held,value⟩ := inputs slot i v hit seen
  rw [CallInventory.value_eq_join,same i held,←CallInventory.value_eq_join] at value
  exact ⟨v,v,value,rfl,touch,_,True.intro,touch⟩

private theorem suppliesFields (facts : Known row s) :
    (field? row).supplies s s := by
  intro slot n src chosen v region pos seen touch
  obtain ⟨col,hit,rfl⟩ := Option.map_eq_some.mp chosen
  obtain ⟨parent,has,part,loc⟩ := Column.picked facts hit v seen
  exact ⟨parent,parent,has,rfl,touch.inside part,_,loc,touch⟩

private theorem Carrier.supplies.orElse (a : Carrier.supplies lhs s t) (b : Carrier.supplies rhs s t) :
    Carrier.supplies (fun slot size => lhs slot size <|> rhs slot size) s t := by
  intro slot n src chosen
  cases hit : lhs slot n
  · exact b slot n _ (by simpa [hit] using chosen)
  · exact a slot n _ (by simpa [hit] using chosen)

private theorem receivedFields (facts : Known row s)
    (windowed : Windows xs ws) (prep : prepareCall s xs ws = .ok (some (args,parents))) :
    Received (fieldRanges rs row f xs ws) rs f s args := by
  refine ⟨prepare_size prep,?_⟩
  intro i src chosen x region pos value touch
  have plain : callRanges rs f xs ws i = some src → src.hit s region pos :=
    fun h => (receivedCall windowed prep).2 i _ h x region pos value touch
  dsimp only [fieldRanges] at chosen
  split at chosen
  · rename_i stride
    cases hit : field? row xs[i] (width rs f.decl i) with
    | none => rw [hit] at chosen; exact plain chosen
    | some field =>
      simp only [hit] at chosen
      cases chosen
      obtain ⟨parent,read,part⟩ := Entry.projected prep windowed.1 windowed.2 i value
      have scale w (h : Entry.window ws i = some w) : w.stride ≤ width rs f.decl i := by
        apply Nat.le_of_eq
        simpa [h] using stride
      exact suppliesFields facts _ _ _ hit parent region pos read (touch.inside (part.within scale))
  · exact plain chosen

private theorem granted_split (here : Live source p names policy root args a)
    (safe : Control p names mode) (stable : views p names)
    (ok : grantedGate p a.frame.proc a.frame.pc gate l r (WindowFact.rows p a.frame.proc origins))
    (before : ExclusiveArgs p.records a.frame.proc a.frame.slots) : Distributed p.records a gate l r := by
  have inputs := here.incoming safe stable
  obtain ⟨initial,stack,hist⟩ := here.history
  rcases (Bool.or_eq_true_iff.mp ok).symm with field | old
  · have facts := WindowFact.observed ⟨_,_,safe,stable,here.site.known⟩ hist origins
    apply (of_decide_eq_true field).split (facts.roots before)
    apply (inputs.supplies .refl).orElse
    apply (suppliesFields facts).orElse
    intro slot n src chosen v region pos seen touch
    cases chosen
    exact ⟨v,v,seen,rfl,touch,_,True.intro,touch⟩
  rcases Bool.or_eq_true_iff.mp old with direct | indirect
  · exact (of_decide_eq_true direct).split before.roots (inputs.supplies .refl)
  obtain ⟨pc,edges⟩ := Bool.and_eq_true_iff.mp indirect
  have known := here.site.known
  apply Path.afterCall hist (bne_iff_ne.mp pc) edges
  intro k s xs ws actual parents child j out past prep body success release eq
  obtain ⟨both,grants⟩ := of_decide_eq_true release
  have same : SameSlots a.frame.proc s a.frame.slots := fun _ held =>
    (Path.descriptor hist safe stable known held).trans (past.descriptor safe stable known held).symm
  have distinct := before.preserves (fun _ held => (same _ held).symm)
  have issued := granted_supplies both success prep body
  rw [←eq] at issued
  exact grants.split distinct.roots ((inputs.supplies same).orElse issued)

def Partitions.requires (plan : Partitions p names) (q : CheckedProc) (s : Slots) :=
  q.decl.name ∈ plan.reaches → ExclusiveArgs p.records q s

private theorem Partitions.link {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (atPC : q.code[pc]? = some (.step (.call name ts xs ws) yes no))
    (target : p.findProc? name = some child) (needed : child.decl.name ∈ cert.reaches) :
    q.decl.name ∈ cert.reaches ∧ xs.length = child.decl.args.length ∧ Windows xs ws ∧
      ∃ origins, Selections p q pc child xs ws (WindowFact.rows p q origins) := by
  obtain ⟨origins,h⟩ := cert.site known atPC
  simp only [partitionSite,target,Option.any_some,List.contains_iff_mem.mpr needed,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  exact ⟨h.1,h.2.1,h.2.2.1,origins,h.2.2.2⟩

theorem Partitions.transfer {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (facts : WindowFact.Evidence p q pc s)
    (allowed : cert.requires q s) (atPC : q.code[pc]? = some (.step (.call name ts xs ws) yes no))
    (target : p.findProc? name = some child) (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    cert.requires child actual := by
  intro needed
  obtain ⟨parent,_,valid,origins,passed⟩ := cert.link known atPC target needed
  rcases passed with direct | fields
  · exact direct.transfer (allowed parent).roots (receivedCall valid prepared) (receivedCall valid prepared)
  · have facts := facts origins
    exact fields.transfer (facts.roots (allowed parent)) (receivedFields facts valid prepared) (receivedFields facts valid prepared)

theorem Partitions.split (cert : Partitions p names) (here : Live source p names policy root args a)
    (safe : Control p names mode) (stable : views p names)
    (allowed : cert.requires a.frame.proc a.frame.slots)
    (dispatch : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (left : Machine.findProc p gate.left.name = .ok l) (right : Machine.findProc p gate.right.name = .ok r) :
    Distributed p.records a gate l r ∧
      cert.requires l (gather a.frame.slots gate.left) ∧ cert.requires r (gather a.frame.slots gate.right) := by
  obtain ⟨_,site,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls _ _ _ dispatch
  have known := here.site.known
  obtain ⟨origins,cut⟩ := cert.site known site
  simp only [partitionSite,dispatch,Bool.and_eq_true,List.contains_iff_mem,Except.toOption,Option.any_some,
    found left,found right,decide_eq_true_eq] at cut
  obtain ⟨_,_,past⟩ := here.history
  obtain ⟨first,last⟩ := WindowFact.arms ⟨_,_,safe,stable,known⟩ past site ls
  exact ⟨granted_split here safe stable cut.2 (allowed cut.1),
    cert.transfer known first allowed ls (found left) (prepare_empty _ _),
    cert.transfer known last allowed rs (found right) (prepare_empty _ _)⟩

theorem Partitions.current (cert : Partitions p names) (input : Registered p names root)
    (safe : Control p names mode) (kept : views p names) (allowed : cert.requires root args)
    (here : Live source p names policy root args a) : cert.requires a.frame.proc a.frame.slots := by
  have path {q start pc s} (body : Registered p names q) (before : cert.requires q start)
      (steps : Path p policy q start pc s) : cert.requires q s :=
    fun need => (before need).preserves (fun _ held => steps.descriptor safe kept body held)
  have stack {child s ks} (saved : Provider.SavedPath p policy (Supply p) root (entrySlots root args) child s ks) :
      cert.requires child s := by
    induction saved with
    | root => exact fun need => (allowed need).preserves (SameSlots.entry here.typedInputs.arity)
    | @push proc _ _ pc slots name _ _ _ _ _ _ _ callee outer prior instr prepared found _ ih =>
      have registered := stays safe input outer
      have target : p.findProc? name = some callee := Checked.findProc?_eq _ _ ▸ found
      intro need
      have arity := (prepare_size prepared).trans (cert.link registered instr target need).2.1
      have delegated := cert.transfer registered (WindowFact.observed ⟨_,_,safe,kept,registered⟩ prior) (path registered ih prior) instr target prepared
      exact (delegated need).preserves (SameSlots.entry arity)
  obtain ⟨_,saved,hist⟩ := here.history
  exact path (stays safe input saved) (stack saved) hist

private theorem liveDescriptor (typed : Composition.Inputs rs q.decl args)
    (edit : editable q.decl i) (value : args[i]! = some (.byteView u)) : Schedule.descriptor q i := by
  have bound := typed.arity ▸ Ownership.inFrame value
  have type : q.decl.args[i].ty.isExclusiveView := by
    simpa [editable_eq,Proc.slots,List.getElem?_append,bound] using edit
  have live := typed.present i _ (getElem?_pos q.decl.args i bound)
  rw [←CallInventory.value_eq_join,value] at live
  simp only [Schedule.descriptor,getElem?_pos q.decl.args i bound,Option.any_some,←live,Option.isSome_some,Bool.true_and]
  cases e : q.decl.args[i].ty <;> simp_all [Ty.isExclusiveView,Ty.isView,Ty.isTypedView,Ty.isMemoryView,Ty.isByteView]

/-- Includes all shared and writable byte and object windows. -/
def borrowed (rs : List Record) (q : CheckedProc) (args : Slots) (r : ByteRegion) (pos : Nat) :=
  ∃ (i : Nat) (v : ByteView), (Schedule.descriptor q i ∨ editable q.decl i) ∧
    args[i]! = some (.byteView v) ∧ covers (v.extent (width rs q.decl i)) r pos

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

theorem Visits.isolated (live : Visits source p names policy q args t)
    (plan : Partitions p names) (safe : Control p names mode) (views : views p names)
    (input : Registered p names q) (given : plan.requires q args) : AtGates p (Isolated p.records) t := by
  induction live with
  | active here =>
    intro path a gate left right seen site lf rf
    cases path with
    | cons bit _ => cases bit <;> contradiction
    | nil =>
      cases seen
      have args := plan.current input safe views given here
      have cut := (plan.split here safe views args site lf rf).1
      obtain ⟨l,r⟩ := here.site.dispatch site lf rf
      exact ⟨cut.1.nonoverlap l.2 r.2,cut.2.nonoverlap r.2 l.2⟩
  | done =>
    intro path _ _ _ _ seen
    cases path with
    | nil => contradiction
    | cons bit _ => cases bit <;> contradiction
  | joining here site lf rf _ _ l r =>
    obtain ⟨lc,rc⟩ := here.site.dispatch site lf rf
    have args := plan.current input safe views given here
    obtain ⟨_,la,ra⟩ := plan.split here safe views args site lf rf
    intro path _ _ _ _ seen
    cases path with
    | nil => contradiction
    | cons bit tail =>
      cases bit
      · exact l lc.1 la tail _ _ _ _ seen
      · exact r rc.1 ra tail _ _ _ _ seen

/-- Separation is an entry premise only. The verified transfers and
    actual window preflight establish it at every recursive dispatch. -/
theorem separated {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (plan : Partitions p c.frame.names) (given : ExclusiveArgs p.records c.proc args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Captures p w.memory (Isolated p.records) c.proc args t v.memory := by
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact Forest.workers (.active input ⟨_,.root,.entry⟩) c.control grants answers
    (Captures.start input.registered typed grants)
    (fun _ own => own.isolated plan c.control (Bool.and_eq_true_iff.mp grants).1 input.registered (fun _ => given)) ran

theorem Granted.protectsSibling (scope : Granted p.records original q args t)
    (step : Event driver p cfg policy t w host u v after)
    (safe : Control p names mode) (ok : permissions p names) (present : BackedBy w.memory original)
    (live : Visits source p names policy f input t) (sibling : Nonoverlap p.records q args other ys)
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
  exact (separated typed grants plan given closed.noReplies (ordinarySchedule (host := ()) ran)).2.2

end Vive.Core.Reference.Interleaving.Hosted
