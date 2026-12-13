-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Context
import Vive.Core.Reference.Interleaving.Execution

/-! A caller may hand out two exclusive pieces of one backing. Its
    complete descriptor stays suspended until the delegated graph exits. -/
namespace Vive.Core.Reference.Interleaving.Projected
open Entry
open Scheduler (Activation Task World)

def authorized (o : Origin) : Addresses :=
  fun r i => ∃ (pos : Nat) (v : ByteView), editableAt o.decl pos ∧
    o.slots[pos]! = some (.byteView v) ∧ covers (extent (o.sizes pos) v) r i

theorem writes_inside (prepare : prepareCall slots xs ws = .ok (some (given,parents)))
    (windows : Windowed d row child.decl xs ws) (allowed : Permitted d row xs)
    (input : Receives p child (rebase 1 row child.decl xs ws)) (fit : Fit [o] row slots) (write : writes (inputs p child) given r i) :
    authorized o r i := by
  obtain ⟨j,width,v,right,live,whereAt⟩ := write
  rw [CallInventory.value_eq_join] at live
  have seen : given[j]? = some (some (.byteView v)) := by cases cell : given[j]? <;> simp_all
  have bound : j < xs.length := (prepare_size prepare) ▸ (Array.getElem?_eq_some_iff.mp seen).1
  have sized : width = strides row xs[j] := by
    rw [←grantWidth right,input.widths]
    exact rebase_width ⟨j,bound⟩
  obtain ⟨edit,_,_⟩ := windows.2.2.2 ⟨j,bound⟩ (inputs_mutable right)
  obtain ⟨parent,atSlot,part⟩ := prepare_byte_view prepare (getElem?_pos xs j bound) seen (n := max 1 width)
    (fun _ hit pos => Nat.le_trans (Nat.le_of_eq ((windows.units ⟨j,bound⟩ hit pos).trans sized.symm))
      (Nat.le_max_right 1 width))
  obtain ⟨roots,w,n,shape,nonempty,below⟩ := fit.origin atSlot
  have grant := (allowed _ (List.getElem_mem bound) edit (by simp [shape,Shape.origin?])).1
  have writable : w = true := by cases w <;> simp_all [Shape.writable]
  obtain ⟨root,member⟩ := List.exists_mem_of_ne_nil roots nonempty
  obtain ⟨f,base,frame,held,within,allow,_⟩ := below root member
  cases List.mem_singleton.mp (List.mem_of_getElem? frame)
  have mutable := allow writable
  simp only [strides,shape,Shape.width] at sized
  rw [←sized] at within
  simp only [ByteOrigin.extent_scale] at part
  exact ⟨_,base,mutable,held,whereAt.inside (within.then part)⟩

/-- A straight-line caller delegates to a complete certified graph.
    The caller may map the child's two answers onto either return. -/
inductive Route (p : Checked) (q : CheckedProc) : Nat → Shapes → Prop
  | jump (site : q.code[pc]? = some (.jump dst)) (next : Route p q dst row) : Route p q pc row
  | step (site : q.code[pc]? = some (.step op y n)) (rule : Setup row op after false)
      (next : Route p q y after) : Route p q pc row
  | delegate (site : q.code[pc]? = some (.step (.call name ts xs (w :: ws)) y n))
      (child : Execution.Certificate p name) (cut : Capabilities.callCut q pc child.proc.decl = plainCut)
      (allowed : Permitted q.decl row xs) (windows : Windowed q.decl row child.proc.decl xs (w::ws))
      (inputs : Receives p child.proc (rebase 1 row child.proc.decl xs (w::ws)))
      (yes : q.code[y]? = some (.ret l)) (no : q.code[n]? = some (.ret r)) : Route p q pc row

private def route (p : Checked) (q : CheckedProc) : (n pc : Nat) → (row : Shapes) → Option (PLift (Route p q pc row))
  | 0,_,_ => none
  | fuel+1,pc,row => do
    match site : q.code[pc]? with
    | some (.jump dst) => return ⟨.jump site (← route p q fuel dst row).down⟩
    | some (.step (.call name _ xs (w::ws)) y n) =>
      let .ok child := Execution.certify p name | none
      match yes : q.code[y]?, no : q.code[n]? with
      | some (.ret _), some (.ret _) =>
        if ok : Capabilities.callCut q pc child.proc.decl = plainCut ∧ Permitted q.decl row xs ∧
            Windowed q.decl row child.proc.decl xs (w::ws) ∧ Receives p child.proc (rebase 1 row child.proc.decl xs (w::ws)) then
          return ⟨.delegate site child ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 yes no⟩
        none
      | _,_ => none
    | some (.step op y _) =>
      let rule ← setup? row op
      if safe : rule.val.2 = false then
        return ⟨.step site (safe ▸ rule.property) (← route p q fuel y rule.val.1).down⟩
      none
    | _ => none

structure Certificate (p : Checked) (name : String) where
  proc : CheckedProc
  found : Machine.findProc p name = .ok proc
  free : proc.decl.capabilities.entry.used = false
  shape : Shapes
  typed : signature p proc.decl = some shape
  known : initialized proc shape = true
  path : Route p proc 0 (locals proc shape)

def certify? (p : Checked) (name : String) : Option (Certificate p name) := do
  match found : Machine.findProc p name with
  | .error _ => none
  | .ok q =>
    if q.decl.nativeLeaf.isSome || q.decl.isMethod || (p.methods.lookup name).isSome then none
    else if free : q.decl.capabilities.entry.used = false then
      match typed : signature p q.decl with
      | some row =>
        if known : initialized q row then
          let path ← route p q q.code.size 0 (locals q row)
          return ⟨q,found,free,row,typed,known,path.down⟩
        none
      | none => none
    else none

inductive Position (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (initial : Memory) : Task → Memory → Prop
  | setup (history : History p policy q (entrySlots q args) pc slots)
      (known : Fit [Origin.entry p q.decl args] row slots) (path : Route p q pc row) :
      Position p policy q args initial (.active {frame := ⟨q,pc,slots⟩,held := noGrants,banks}) initial
  | child (c : Execution.Certificate p name) (k : Context) (work : ongoing t)
      (live : Execution.Invariant c policy given initial t m)
      (within : ∀ r i, writes (inputs p c.proc) given r i → authorized (Origin.entry p q.decl args) r i)
      (receipt : ∀ tag s, Arrived p policy c.proc given s tag → ∃ pc out l,
        k.resume tag s = ⟨q,pc,out⟩ ∧ History p policy q (entrySlots q args) pc out ∧ q.code[pc]? = some (.ret l)) :
      Position p policy q args initial (k.enclose banks t) m
  | resume (history : History p policy q (entrySlots q args) pc slots) (stop : q.code[pc]? = some (.ret tag)) :
      Position p policy q args initial (.active {frame := ⟨q,pc,slots⟩,held := noGrants,banks}) m
  | done (path : ReturnedAt p policy q args slots tag) :
      Position p policy q args initial (.returned (.returned tag slots) noGrants banks) m

private theorem Position.step {q : CheckedProc} (ready : Origin.valid (Origin.entry p q.decl args) m)
    (state : Position p policy q args m t w.memory) :
    ∃ next v, Scheduler.step p cfg policy tick w t = .ok (next,v) ∧
      Confined (authorized (Origin.entry p q.decl args)) w.memory v.memory ∧ Position p policy q args m next v.memory := by
  generalize mem : w.memory = current at state ⊢
  cases state with
  | @setup pc slots row banks prior known path =>
    subst m
    cases path with
    | jump site next =>
      refine ⟨_,w,?_,.refl,.setup (banks := banks) (.jump prior site) known next⟩
      simp [Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
    | step site rule onward =>
      rcases rule.sound (policy := policy) (m := w.memory) known with ⟨_,done,fit⟩ | ⟨bad,_⟩
      · obtain ⟨_,ran⟩ := rule.runs (a := ⟨⟨_,_,slots⟩,[],noGrants,banks,[]⟩) (p := p) (cfg := cfg) (w := w) site done
        exact ⟨_,w,ran,.refl,.setup (.op prior site done) fit onward⟩
      · contradiction
    | @delegate _ name ts xs first ws y n _ l r site child cut allowed windows input yes no =>
      rcases windows.prepare known (known.valid ready.first allowed) with refused|⟨given,parents,take,shape,safe⟩
      · exact ⟨_,w,rejectedCall site refused,.refl,.resume (.windowRefused prior site refused) no⟩
      obtain ⟨inner,v,ran,same⟩ := enterCall (cfg := cfg) (policy := policy) (w := w)
        (stack := []) (banks := banks) (saved := []) site take child.found child.body.ordinary cut
      let k : Context := ⟨Machine.Frame.save ⟨q,pc,slots⟩ xs parents y n,banks,q.decl.body[pc]!.tailCall⟩
      have sized := input.widths
      have prepared : Execution.Prepared child given w.memory := by
        refine ⟨shape.receives input,?_,?_⟩ <;> rw [Execution.Certificate.widths,sized]
        · exact safe.1
        · exact safe.2
      have start := Execution.initial (policy := policy) (banks := inner) prepared
      unfold Execution.start at start
      rw [Entry.ungranted _ child.free] at start
      refine ⟨_,v,ran,?_,?_⟩
      · rw [same]; exact .refl
      rw [same]
      refine .child (banks := #[]) child k rfl start (fun _ _ hit => writes_inside take windows allowed input known hit) ?_
      intro tag out arrived
      obtain ⟨_,path,stop⟩ := arrived.path
      have done := History.call prior site take (procedure child.found) path stop
      cases tag
      · exact ⟨_,_,_,rfl,done,no⟩
      · exact ⟨_,_,_,rfl,done,yes⟩
  | @child name t given _ bs child k work live within receipt =>
    subst current
    obtain ⟨next,v,ran,held,limited,_⟩ := live.active.step (cfg := cfg) (tick := tick) live.prepared.backed live.prepared.apart
    obtain ⟨merged,saved⟩ := live.active.enclose (bs := bs) k live.prepared.backed work ran
    have valid : Execution.Invariant child policy given m next v.memory :=
      ⟨held,{live.prepared with backed := live.prepared.backed.kept limited},live.memory.trans limited⟩
    refine ⟨_,v,saved,limited.weaken within,?_⟩
    by_cases running : ongoing next
    · exact .child child k running valid within receipt
    cases next <;> try contradiction
    obtain ⟨tag,slots,rfl,rfl,arrived⟩ := valid.returned
    obtain ⟨_,_,_,resumed,history,stop⟩ := receipt tag slots arrived
    simp only [Context.enclose,resumed]
    exact .resume history stop
  | @resume pc slots tag banks _ prior site =>
    subst current
    refine ⟨.returned (.returned tag slots) noGrants banks,w,?_,.refl,.done ⟨_,prior,site⟩⟩
    simp [Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,bind,Except.bind,pure,Except.pure]
  | done path => subst current; exact ⟨_,w,rfl,.refl,.done path⟩

private theorem Position.run {q : CheckedProc} (ready : Origin.valid (Origin.entry p q.decl args) m)
    (live : Position p policy q args m t w.memory) (ticks : List Nat) :
    ∃ u v, Schedule.run p cfg policy t w ticks = .ok (u,v) ∧
      Confined (authorized (Origin.entry p q.decl args)) w.memory v.memory ∧ Position p policy q args m u v.memory := by
  induction ticks generalizing t w with
  | nil => exact ⟨t,w,rfl,.refl,live⟩
  | cons tick ticks ih =>
    obtain ⟨u,v,ran,before,next⟩ := live.step (cfg := cfg) (tick := tick) ready
    obtain ⟨_,_,done,after,last⟩ := ih next
    exact ⟨_,_,by simpa [Schedule.run,ran,bind,Except.bind] using done,before.trans after,last⟩

theorem prefixes {c : Certificate p name} (ready : Arguments p c.proc.decl args w.memory) (ticks : List Nat) :
    ∃ t v, Schedule.run p cfg policy (Execution.start c.proc args banks) w ticks = .ok (t,v) ∧
      Confined (authorized (Origin.entry p c.proc.decl args)) w.memory v.memory ∧ Position p policy c.proc args w.memory t v.memory := by
  obtain ⟨_,h,fit,safe⟩ := ready
  cases Option.some.inj (h.symm.trans c.typed)
  unfold Execution.start
  rw [Entry.ungranted _ c.free]
  exact (Position.setup .entry (fit.enter c.known) c.path).run safe ticks

theorem Position.returned (h : Position p policy q args m t n) (exit : t = .returned stop resources banks) :
    ∃ tag slots, stop = .returned tag slots ∧ resources = noGrants ∧ ReturnedAt p policy q args slots tag := by
  cases h with
  | done path => cases exit; exact ⟨_,_,rfl,rfl,path⟩
  | child c k running state within resume =>
    cases state.active <;> contradiction
  | setup | resume => cases exit

/-- Every projected continuation exits normally if it finishes. The
    ordinary history certificate then establishes its declared exits
    and descriptor restoration on the original, unsplit caller frame. -/
theorem execute {c : Certificate p name} (ready : Arguments p c.proc.decl args m)
    (frame : FrameOccupancy.Composition.Certificate source p name)
    (typed : FrameOccupancy.Composition.Inputs p.records c.proc.decl args)
    (stable : ∀ q ∈ p.procs, q.code.all (Schedule.stable p q) = true)
    (ran : Scheduler.execute p c.proc args (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    ∃ tag slots, out.stop = .returned tag slots ∧ out.held = noGrants ∧
      FrameOccupancy.Composition.Returned c.proc.decl args tag slots ∧
      (∀ i : Fin c.proc.decl.args.length, Schedule.descriptor c.proc i.val → slots[i.val]? = args[i.val]?) ∧
      Confined (authorized (Origin.entry p c.proc.decl args)) m out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model
  let boot := Scheduler.rootBanks c.proc args g m
  change ∃ ticks last w, Schedule.run p cfg policy (Execution.start c.proc args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨ticks,last,w,done,same⟩ := observed
  obtain ⟨_,_,seen,limited,live⟩ := prefixes (cfg := cfg) (policy := policy) (w := boot.2) (banks := boot.1) ready ticks
  cases seen.symm.trans done
  obtain ⟨tag,slots,exit,auth,_,path,stop⟩ := live.returned rfl
  have found := procedure c.found
  have resolved : p.findProc? name = some c.proc := by rwa [Checked.findProc?_eq]
  refine ⟨tag,slots,exit,auth,FrameOccupancy.Composition.atReturn frame resolved typed path stop,?_,same ▸ limited⟩
  intro i original
  have bound : i.val < args.size := typed.arity.symm ▸ i.isLt
  rw [Schedule.descriptor_kept stable (List.mem_of_find?_eq_some found) original path,entrySlots_arg bound]

end Vive.Core.Reference.Interleaving.Projected
