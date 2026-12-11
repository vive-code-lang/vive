-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Operations
import Vive.Core.Reference.FrameOccupancy.Composition.Rules
import Vive.Core.Reference.FrameOccupancy.Composition.FrameProof
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.Reference.Provider.Execution
import Vive.Core.Reference.ParallelReturn
import Vive.Core.VacantSuffixProof

/-! A certified call graph preserves its frame contracts through Reference execution. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

open Rules

private theorem possible (path : Provider.History p policy supplied q start pc s)
    (raw : runOp policy s m op = .ok out) (refused : ¬ out.ok = true)
    (v : Option (VacantSuffix.Certificate q.code (CallFrame.infer p))) : impossible v pc op = false := by
  cases op <;> try rfl
  cases v with
  | none => rfl
  | some c =>
    apply Bool.eq_false_iff.mpr
    intro proved
    exact refused (c.onHistory (CallFrame.inferred_valid p) path proved raw)

private theorem observed_possible (obs : Provider.Observed d op s ok t)
    (v : Option (VacantSuffix.Certificate code plan)) : impossible v pc op = false := by cases obs <;> rfl

private theorem denied_possible (eligible : Provider.canRefuse op)
    (v : Option (VacantSuffix.Certificate code plan)) : impossible v pc op = false := by
  cases Provider.mayDeny eligible <;> rfl

/-- The machine never changes activation size. An absent flow row cannot
    describe a reachable PC of a nonempty frame. -/
private theorem Rules.Body.lookup {start : Slots} (body : Body source program names proc rows)
    (entered : Matches program.records args (factsAt program.records proc.decl rows 0) start)
    (path : Provider.History program policy (Supply program.records) proc start pc slots)
    (here : Matches program.records args (factsAt program.records proc.decl rows pc) slots)
    (atPC : proc.code[pc]? = some instr) : At program names proc.decl (factsAt program.records proc.decl rows) pc (edge (VacantSuffix.analyze proc.code (CallFrame.infer program)) pc instr) :=
  (body.site pc instr atPC (here.realizes.size_eq.trans ((Provider.History.frame_size path).trans entered.realizes.size_eq.symm))).1

private theorem Rules.Body.enter (body : Body source program names proc rows) (inputs : Inputs program.records proc.decl args) :
    Matches program.records args (factsAt program.records proc.decl rows 0) (entrySlots proc args) := by
  obtain ⟨_,init,start⟩ := body.start
  exact (Matches.initial inputs
    (entry proc args init inputs.arity inputs.present inputs.bytes body.declared)).weaken start

private theorem Certificate.body (cert : Certificate source program entryName hosted)
    (member : name ∈ cert.names) (resolved : program.findProc? name = some proc)
    (ordinary : hosted = false ∨ name = entryName ∨ proc.code.isEmpty = false ∨ proc.decl.nativeLeaf.isSome = false) :
    ∃ rows, Body source program cert.names proc rows := by
  rcases cert.bodies name member with ⟨_,rows,found,body⟩ | ⟨yes,other,leaf⟩
  · cases Option.some.inj (found.symm.trans resolved)
    exact ⟨rows,body⟩
  · simp only [Supplied,resolved,Option.any_some,Bool.and_eq_true] at leaf
    rcases ordinary with h | h | h | h <;> simp_all

theorem denied_edge (eligible : Provider.canRefuse op)
    (computed : primitive rs d a op = some edges) : edges.no = some a := by
  cases op <;> try contradiction
  case alloc | fromWords | joinStart => cases computed; rfl
  case reserve =>
    simp only [primitive,simple,projection,aggregate,storage,sparse,octets,growth,transfers,dense,slices,copies,variants,compact,host,objects] at computed
    split at computed <;> cases computed <;> rfl

theorem scheduled_edge (seen : Matches rs args a s) (observed : Provider.Observed d op s ok next)
    (known : primitive rs d a op = some edges) : edges.observed rs args ⟨ok,next,{}⟩ := by
  cases observed <;> cases known
  case received.refl | restored.refl => exact seen.put _ (Fact.stored .word)
  case viewed.refl | copied.refl => exact seen.put _ (Fact.stored .owner)
  case cleared.refl => exact seen.clear _
  case protocol.refl op other => cases op <;> first | contradiction | cases ok <;> first | exact seen | exact ⟨_,rfl,seen⟩
  all_goals first | exact seen | exact ⟨_,rfl,seen⟩ | cases ok <;> first | exact seen | exact ⟨_,rfl,seen⟩

private theorem Step.enters (rule : Step p names d row yes no (.call name types xs ws))
    (seen : Matches p.records args row slots)
    (found : p.procs.find? (·.decl.name == name) = some child)
    (prepared : prepareCall slots xs ws = .ok (some (actual,parents))) :
    name ∈ names ∧ Inputs p.records child.decl actual := by
  cases rule with
  | op computed => cases computed
  | call covered resolved fits _ windows _ _ =>
    rw [Checked.findProc?_eq,found] at resolved
    cases resolved
    obtain ⟨children,rfl,order,_⟩ := prepare_views prepared
    exact ⟨covered,((seen.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)).inputs fits⟩

theorem Step.resumed (rule : Step p names d row yes no (.call name types xs ws))
    (seen : Matches p.records args row slots)
    (found : Machine.findProc p name = .ok child)
    (prepared : prepareCall slots xs ws = .ok (some (actual,parents)))
    (delivered : Outputs p.records child.decl actual ok resultSlots)
    (returnable : .ret ok ∈ child.code ∨ child.decl.nativeLeaf.isSome) :
    Matches p.records args (if ok then yes else no)
      (restoreArgs (moveArgs slots xs) xs (restoreParents parents resultSlots)) := by
  cases rule with
  | op computed => cases computed
  | call _ resolved _ _ windows _ restore =>
    rw [Checked.findProc?_eq,Provider.resolved found] at resolved
    cases resolved
    obtain ⟨children,rfl,order,kept⟩ := prepare_views prepared
    have actual := (seen.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)
    have published := Matches.views delivered _ (fun i hit => (windows i (List.mem_reverse.mp (kept ▸ hit))).2 _)
    exact (seen.resume _ actual published).weaken (restore _ returnable)

private theorem fromList {p : Checked} (found : p.procs.find? (·.decl.name == name) = some child) :
    Machine.findProc p name = .ok child := by simp [Machine.findProc,Checked.findProc?_eq,found]

private theorem walk (cert : Certificate source program root hosted)
    (path : Provider.History program policy (Supply program.records) proc start pc slots)
    (body : Body source program cert.names proc rows)
    (entered : Matches program.records args (factsAt program.records proc.decl rows 0) start) :
    Matches program.records args (factsAt program.records proc.decl rows pc) slots := by
  induction path generalizing rows args with
  | entry => exact entered
  | jump prior site ih =>
    have before := ih body entered
    exact before.weaken (body.lookup entered prior before site)
  | op prior site ran ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases ran
    | op computed success refusal =>
      have after := primitive_sound before ran computed
      unfold Edges.observed at after
      split at after <;> rename_i ok
      · simpa only [ok,if_true] using after.weaken success
      · obtain ⟨b,edge,seen⟩ := after
        simpa only [if_neg ok, possible prior ran ok, Bool.false_eq_true, if_false] using seen.weaken (refusal b edge)
  | scheduled prior site observed ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases observed
    | op computed success refusal =>
      have after := scheduled_edge before observed computed
      simp only [Edges.observed] at after
      split at after <;> rename_i ok
      · simpa only [ok,if_true] using after.weaken success
      · obtain ⟨b,edge,seen⟩ := after
        simpa only [if_neg ok,observed_possible observed,Bool.false_eq_true,if_false] using seen.weaken (refusal b edge)
  | denied prior site eligible ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases eligible
    | op computed _ refusal =>
      simpa only [denied_possible eligible,Bool.false_eq_true,if_false] using before.weaken (refusal _ (denied_edge eligible computed))
  | windowRefused prior site _ ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | op computed => cases computed
    | call _ _ _ preflight _ _ _ => exact before.weaken (preflight rfl)
  | @call _ _ _ _ _ _ _ _ _ _ _ _ target ret _ _ prior site prepared found call exit ih inner =>
    have before := ih body entered
    have rule := body.lookup entered prior before site
    simp only [edge,impossible,Bool.false_eq_true,if_false] at rule
    obtain ⟨covered,actual⟩ := Step.enters rule before found prepared
    have has : target.code.isEmpty = false := by
      have inside := (Array.getElem?_eq_some_iff.mp exit).1
      change (target.code.size == 0) = false
      exact beq_eq_false_iff_ne.mpr (by omega)
    obtain ⟨_,callee⟩ := cert.body covered (by simpa using found) (.inr (.inr (.inl has)))
    have initial := callee.enter actual
    have after := inner callee initial
    have result := after.weaken (callee.lookup initial call after exit)
    simpa only [apply_ite] using Step.resumed rule before (fromList found) prepared result (.inl (Array.mem_of_getElem? exit))
  | native prior site prepared found leaf given ih =>
    have before := ih body entered
    have rule := body.lookup entered prior before site
    simp only [edge,impossible,Bool.false_eq_true,if_false] at rule
    have typed := (Step.enters rule before found prepared).2
    simpa only [apply_ite] using Step.resumed rule before (fromList found) prepared (given typed) (.inr (by simp [leaf]))

/-- All flow facts at a visited instruction refer to the arguments this
    activation received, including after nested calls and provider replies. -/
theorem suppliedHistory (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : Provider.History program policy (Supply program.records) proc (entrySlots proc args) pc slots) :
    ∃ rows, Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Matches program.records args (factsAt program.records proc.decl rows pc) slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
  exact ⟨rows,body.flow,walk cert path body (body.enter inputs)⟩

/-- At every visited PC of the certified entry frame, including ordinary
    returns from nested calls, the physical slots realize the flow analysis. -/
theorem history (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) :
    ∃ rows, Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (rows[pc]?.join.getD #[]) slots := by
  obtain ⟨rows,flow,seen⟩ := suppliedHistory cert resolved inputs (Provider.History.lift path)
  exact ⟨rows,flow,seen.realizes⟩

private theorem savedEntry (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (saved : SavedPath program policy proc (entrySlots proc args) child start stack) :
    ∃ values rows, Body source program cert.names child rows ∧ Matches program.records values (factsAt program.records child.decl rows 0) start := by
  induction saved with
  | root =>
    obtain ⟨_,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
    exact ⟨_,_,body,body.enter inputs⟩
  | push _ prior site prepared found ih =>
    obtain ⟨_,_,body,entry⟩ := ih
    have seen := walk cert (Provider.History.lift prior) body entry
    obtain ⟨member,typed⟩ := Step.enters (body.lookup entry (Provider.History.lift prior) seen site) seen found prepared
    obtain ⟨_,callee⟩ := cert.body member (by simpa using found) (.inl rfl)
    exact ⟨_,_,callee,callee.enter typed⟩

/-- The current frame may belong to an ordinary helper. Its physical
    arguments are derived from the original caller and intervening calls. -/
theorem current (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (active : Current program policy proc (entrySlots proc args) frame stack) :
    ∃ rows, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (rows[frame.pc]?.join.getD #[]) frame.slots := by
  obtain ⟨_,saved,path⟩ := active
  obtain ⟨_,_,body,start⟩ := savedEntry cert resolved inputs saved
  exact ⟨_,body.flow,(walk cert (Provider.History.lift path) body start).realizes⟩

private theorem suppliedEntry (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (saved : Provider.SavedPath program policy (Supply program.records) proc (entrySlots proc args) child start stack) :
    ∃ values rows, Body source program cert.names child rows ∧ Matches program.records values (factsAt program.records child.decl rows 0) start := by
  induction saved with
  | root =>
    obtain ⟨_,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
    exact ⟨_,_,body,body.enter inputs⟩
  | push _ prior site prepared found ordinary ih =>
    obtain ⟨_,_,body,entry⟩ := ih
    have seen := walk cert prior body entry
    obtain ⟨member,typed⟩ := Step.enters (body.lookup entry prior seen site) seen found prepared
    obtain ⟨_,callee⟩ := cert.body member (by simpa using found) (.inr (.inr (.inr ordinary)))
    exact ⟨_,_,callee,callee.enter typed⟩

theorem suppliedCurrent (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (active : Provider.Current program policy (Supply program.records) proc (entrySlots proc args) frame stack) :
    ∃ rows, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (state rows frame.pc) frame.slots ∧
      ∃ values, Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots := by
  obtain ⟨_,saved,path⟩ := active
  obtain ⟨_,_,body,start⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body start
  exact ⟨_,body.flow,seen.realizes,_,seen⟩

theorem Certificate.value {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (read : liveAt frame.slots i = .ok v) :
    Shaped program.records (layout program.records (slotAt frame.proc.decl i).ty) v := by
  obtain ⟨_,_,_,_,seen⟩ := suppliedCurrent cert resolved inputs current
  exact Matches.typedSlot seen (source_slot read)

theorem Certificate.transfers {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some instr) :
    ∃ rows values, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots ∧
      Ownership.safeAt program.records frame.proc.decl (factsAt program.records frame.proc.decl rows frame.pc) instr := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  exact ⟨_,_,body.flow,seen,(body.site _ _ site (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))).2.2⟩

/-- Recover the specific primitive transfer checked at the current PC. -/
theorem Certificate.operation {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some (.step op yes no))
    (localOp : ∀ name types slots windows, op ≠ .call name types slots windows) :
    ∃ rows values edges, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      (state rows frame.pc).size = (state rows 0).size ∧
      Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots ∧
      primitive program.records frame.proc.decl (factsAt program.records frame.proc.decl rows frame.pc) op = some edges := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  cases body.lookup entry path seen site with
  | call => exact (localOp _ _ _ _ rfl).elim
  | op computed _ _ => exact ⟨_,_,_,body.flow,seen.realizes.size_eq.trans
      ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm),seen,computed⟩

theorem Certificate.unpacks {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some (.step (.unpack src ids) yes no))
    (held : liveAt frame.slots src = .ok (.record vs)) : ids.length ≤ vs.length := by
  obtain ⟨_,_,_,_,_,seen,computed⟩ := cert.operation resolved inputs current site (by simp)
  exact Nat.le_of_eq (unpack_size seen computed held)

end Vive.Core.Reference.FrameOccupancy.Composition

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

/-- Count nested owners once as a frame is suspended and restored. -/
structure Capture (rs : List Record) (d : Proc) (s : Slots) (xs : List Nat)
    (actual : Slots) (parents : List (Nat × ByteView)) : Prop where
  typed : Inputs rs d actual
  entered : ∀ a : Asset, a.frame actual + a.frame (moveArgs s xs) = a.frame s
  returned : ∀ (a : Asset) {ok : Bool} {slots : Slots}, Outputs rs d actual ok slots →
    a.frame (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) = a.frame (moveArgs s xs) + a.frame slots

end Vive.Core.Reference.Ownership

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check Rules

theorem Step.capture (step : Step p names d row y n (.call name types xs ws))
    (seen : Matches p.records args row beforeSlots) (guard : Ownership.safeOp p.records row (.call name types xs ws))
    (found : Machine.findProc p name = .ok child) (prepared : prepareCall beforeSlots xs ws = .ok (some (actual,parents))) :
    Ownership.Capture p.records child.decl beforeSlots xs actual parents := by
  cases step with
  | op computed => cases computed
  | call _ resolved fits _ windows aliases _ =>
    rw [Checked.findProc?_eq,Provider.resolved found] at resolved
    cases resolved
    have inside : ∀ i ∈ xs, i < beforeSlots.size := by
      intro i hit
      rw [← seen.size]
      exact of_decide_eq_true (List.all_eq_true.mp guard i hit)
    have arity := prepare_size prepared
    obtain ⟨children,rfl,order,kept⟩ := prepare_views prepared
    have input := seen.gathered xs
    have typed := (input.views children (fun i hit => (windows i (order ▸ hit)).1)).inputs fits
    refine ⟨typed,fun a => ?_,fun a ok slots done => ?_⟩
    · have before := a.views (gatherArgs beforeSlots xs) children (fun i hit =>
        Ownership.omitted a (input.slot i) (by rw [(windows i (order ▸ hit)).1];rfl))
      change a.frame (restoreParents children (gatherArgs beforeSlots xs)) + _ = _
      rw [before.1,gatherArgs,Ownership.Asset.gathered,Nat.add_comm]
      apply a.moveShared beforeSlots _ inside
      have aliasFree : (xs.zipIdx.map Prod.fst).Pairwise (fun i j => i ≠ j ∨ a.slot beforeSlots[i]! = 0) := by
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ aliases
        intro p q h
        exact h.imp_right (fun good => Ownership.omitted a (seen.slot p.1) good.1)
      simpa using aliasFree
    · have restored := a.views slots parents (fun i hit =>
        Ownership.omitted a (done.slot i) (by rw [(windows i (List.mem_reverse.mp (kept ▸ hit))).2 ok]; rfl))
      have distinct : xs.zipIdx.Pairwise (fun p q => p.1 ≠ q.1 ∨ a.slot (restoreParents parents slots)[p.2]! = 0) := by
        apply List.Pairwise.imp _ aliases
        intro p q h
        exact h.imp_right (fun good => (restored.2 _).trans (Ownership.omitted a (done.slot p.2) (good.2 ok)))
      rw [a.restoreShared beforeSlots xs _ distinct inside (fun i past => by
        rw [restored.2 i]
        exact done.free a (by rw [← typed.arity,gatherArgs,arity]; exact past)),restored.1]

theorem Certificate.called {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : Machine.findProc program name = .ok child)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    Ownership.Capture program.records child.decl f.slots xs actual parents := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  have atSite := body.site _ _ site (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))
  exact Step.capture atSite.1 seen atSite.2.2 found prepared

theorem Certificate.prepare {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : Machine.findProc program name = .ok child)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    Inputs program.records child.decl actual :=
  (cert.called resolved inputs current site found prepared).typed

private def Certificate.restrictRoot (cert : Certificate source program name hosted)
    (member : target ∈ cert.names) (found : program.findProc? target = some child)
    (ordinary : child.decl.nativeLeaf.isSome = false) : Certificate source program target hosted := by
  refine ⟨cert.names,member,fun n hit => ?_⟩
  rcases cert.bodies n hit with localBody | ⟨enabled,_,leaf⟩
  · exact .inl localBody
  · refine .inr ⟨enabled,?_,leaf⟩
    rintro rfl
    simp_all [Supplied]

theorem Certificate.forChild {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : program.findProc? name = some child) (ordinary : child.decl.nativeLeaf.isSome = false) :
    Nonempty (Certificate source program name hosted) := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  cases body.lookup entry path (walk cert path body entry) site with
  | op computed => cases computed
  | call member => exact ⟨cert.restrictRoot member found ordinary⟩

private theorem Certificate.worker (cert : Certificate source program name hosted)
    (seen : Matches program.records args a slots) (arm : Parallel.Arm)
    (resolved : Machine.findProc program arm.name = .ok child)
    (start : ready program cert.names a arm) :
    Inputs program.records child.decl (gatherArgs slots arm.slots) ∧
      Nonempty (Certificate source program arm.name hosted) ∧ child.decl.nativeLeaf.isSome = false := by
  have found : program.findProc? arm.name = some child := by
    simpa only [Checked.findProc?_eq] using Provider.resolved resolved
  simp only [ready,found,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at start
  obtain ⟨member,ordinary,fits⟩ := start
  have body : child.decl.nativeLeaf.isSome = false := by simpa using ordinary
  exact ⟨(seen.gathered _).inputs fits,⟨cert.restrictRoot member found body⟩,body⟩

theorem Certificate.dispatch {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (active : Parallel.site f.proc f.pc = .ok gate)
    (lf : Machine.findProc program gate.left.name = .ok left)
    (rf : Machine.findProc program gate.right.name = .ok right) :
    Inputs program.records left.decl ((gate.left.slots.map fun j => f.slots[j]!).toArray) ∧
    Inputs program.records right.decl ((gate.right.slots.map fun j => f.slots[j]!).toArray) ∧
    Nonempty (Certificate source program gate.left.name hosted) ∧
    Nonempty (Certificate source program gate.right.name hosted) ∧
    left.decl.nativeLeaf.isSome = false ∧ right.decl.nativeLeaf.isSome = false := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  have atGate := (ParallelReturn.site_calls _ _ _ active).2.1
  have both := (body.site _ _ atGate (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))).2.1
  simp only [dispatchable,active,Bool.and_eq_true] at both
  obtain ⟨ls,lc,lo⟩ := cert.worker seen _ lf both.1
  obtain ⟨rs,rc,ro⟩ := cert.worker seen _ rf both.2
  exact ⟨ls,rs,lc,rc,lo,ro⟩

theorem suppliedReturn (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : Provider.History program policy (Supply program.records) proc (entrySlots proc args) pc slots)
    (site : proc.code[pc]? = some (.ret ok)) : Outputs program.records proc.decl args ok slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
  have start := body.enter inputs
  have reached := walk cert path body start
  exact reached.weaken (body.lookup start path reached site)

theorem atReturn (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) (site : proc.code[pc]? = some (.ret ok)) :
    Returned proc.decl args ok slots :=
  (suppliedReturn cert resolved inputs (Provider.History.lift path) site).returned

/-- Any ordinary return of the actual fuel-bounded machine obeys the
    declared occupancy and reference origins, on the exit actually taken. -/
theorem returned (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (ran : Machine.exec program policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,final)) :
    Returned proc.decl args ok slots := by
  obtain ⟨_,path,site⟩ := history_of_exec ran
  exact atReturn cert resolved inputs path site

end Vive.Core.Reference.FrameOccupancy.Composition
