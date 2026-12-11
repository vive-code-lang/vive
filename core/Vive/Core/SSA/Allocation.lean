-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

/-! Allocation preserves operand types, permissions and child coordinates.
    The read and coordinate proofs use the correspondence between
    graph sites and source instructions, including unreachable code. -/
namespace Vive.Core.SSA

open Builder (SiteEffects Definition footprint collect assignedHomes namedWords assign preserveHome assemble)

private theorem Builder.SiteEffects.clear_effect (f : SlotEffect → α)
    (item : op = .clear i ∨ ∃ ids, op = .endLoans ids ∧ i ∈ ids) :
    (footprint deferred pc (.step op yes no) ret disposal calls kept).withSlot i f =
      f ⟨false, some (.value .vacant), none⟩ := by
  let clear : Nat → StateM SiteEffects Nat := fun j s =>
    (j, {reads := s.reads, success := (j,.value .vacant)::s.success, refusal := s.refusal})
  have go (xs : List Nat) (ys : List (Nat × Definition))
      (member : i ∈ xs ∨ ys.lookup i = some (.value .vacant)) :
      ((xs.mapM clear).run {success := ys}).2.withSlot i f = f ⟨false, some (.value .vacant), none⟩ := by
    induction xs generalizing ys with
    | nil =>
      change f (⟨false,ys.lookup i,none⟩ : SlotEffect) = _
      rw [member.resolve_left (by simp)]
    | cons x xs ih =>
      rw [List.mapM_cons]
      apply ih ((x,.value .vacant)::ys)
      by_cases same : i = x
      · subst x; simp
      · simpa [same,List.lookup_cons,show (i == x) = false by simp [same]] using member
  rcases item with rfl | ⟨xs,rfl,h⟩
  · exact go [i] [] (.inl (by simp))
  · exact go xs [] (.inl h)

private theorem Builder.SiteEffects.bind_clear
    (item : op = .clear i ∨ ∃ ids, op = .endLoans ids ∧ i ∈ ids) :
    let info := footprint deferred pc (.step op yes no) ret disposal calls kept
    info.bindHome fixed row live permit .clear i = (info.bindSlot fixed row live i).atHome permit .clear := by
  cases live
  · rfl
  simp only [bindHome, bindSlot, if_true, clear_effect _ item]
  rfl

/-- Binding by role agrees with the full footprint on every operand of every opcode. -/
private theorem Builder.SiteEffects.bind_effects (op : Op) (word : Arg → Word) :
    let info := footprint deferred pc (.step op yes no) ret disposal calls kept
    op.mapOperands (info.bindHome fixed row live permit) word =
    op.mapOperands (fun role i => (info.bindSlot fixed row live i).atHome permit role) word := by
  cases op <;> try rfl
  case destination x | host x | protocol x | bank x | returnOctets _ _ x | caseOf _ _ _ x => cases x <;> rfl
  case object x =>
    cases x <;> try rfl
    rename_i edit; cases edit <;> rfl
  case clear i => exact congrArg Operation.clear (bind_clear (op:=.clear i) (.inl rfl))
  case endLoans xs =>
    simp only [Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]
    exact congrArg Operation.endLoans (List.map_congr_left fun i mem => bind_clear (.inr ⟨xs,rfl,mem⟩))

private theorem Builder.SiteEffects.original {info : SiteEffects} : (info.bindSlot fixed row live i).home = i := by
  cases live <;> rfl

private theorem Builder.SiteEffects.originalHome {info : SiteEffects} : (info.bindHome fixed row live perm role i).home = i := by
  unfold bindHome
  split
  · cases live <;> rfl
  · exact Binding.original.trans Builder.SiteEffects.original

/-- A source step encodes a register argument using its site's value
    row and retains each slot's original storage index in its binding. -/
def Encodes (g : Graph) (code : Array Core.Instr) :=
  ∀ (pc : Nat) op y n, code[pc]? = some (.step op y n) →
    ∃ (site : Site) (s : IR.Role → Nat → Binding) (live : Naming),
      g.sites[pc]? = some site ∧ (∀ r i, (s r i).home = i) ∧
      site.instruction = .step (op.mapOperands s (bindWord g.fixedInputs g.values[pc]! live)) y n

theorem build_encodes (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) : Encodes (build d code calls retained) code := by
  intro pc op y n hit
  rw [build_sites,Array.getElem?_mapIdx,hit]
  refine ⟨_,_,_,rfl,?_,rfl⟩
  intro r i
  exact Builder.SiteEffects.originalHome

def RecordedHomes (key : Nat → Value) (reads : List Nat) (homes : List (Value × Nat)) :=
  ∀ v j, (v,j) ∈ homes → key j = v ∧ ∃ i ∈ reads, key i = v ∧ (j = i ∨ v.home? = some j)

private theorem assigned_from {info : Builder.SiteEffects} :
    RecordedHomes (keyAt fixed row) info.reads (assignedHomes fixed row info snapshot) := by
  intro v j found
  obtain ⟨i,use_,pair⟩ := List.mem_map.mp found
  let key := keyAt fixed row
  let choose := (key i).home?.filter fun home => home == i || valueIn fixed row home == some (key i)
  let home := (if snapshot then none else choose).getD i
  change (key i,home) = (v,j) at pair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have origin : home = i ∨ ((key i).home? = some home ∧ key home = key i) := by
    unfold home
    cases snapshot <;> try exact .inl rfl
    change choose.getD i = i ∨ ((key i).home? = some (choose.getD i) ∧ key (choose.getD i) = key i)
    cases h : choose
    · exact .inl rfl
    rename_i chosen
    obtain ⟨where_,test⟩ := Option.filter_eq_some.mp h
    rcases Bool.or_eq_true_iff.mp test with eq | same
    · exact .inl (eq_of_beq eq)
    refine .inr ⟨where_,?_⟩
    change (valueIn fixed row chosen).getD .vacant = key i
    rw [eq_of_beq same]; rfl
  rcases origin with eq | ⟨candidate,same⟩
  · rw [eq]; exact ⟨rfl,i,use_,rfl,.inl rfl⟩
  exact ⟨same,i,use_,rfl,.inr candidate⟩

private theorem reads_from {info : Builder.SiteEffects} (ins : Core.Instr) :
    RecordedHomes (keyAt fixed row) info.reads (assign layout fixed returns row info live snapshot ins).homes := by
  cases ins
  case step => exact assigned_from
  case ret =>
    intro v j found
    obtain ⟨i,mem,pair⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨rfl,_,mem,rfl,.inl rfl⟩
  all_goals intro _ _ h; contradiction

private theorem assign_keys (ins : Core.Instr) :
    Representatives (keyAt fixed row) (assign layout fixed returns row info live snapshot ins).homes :=
  fun _ _ member => (reads_from ins _ _ member).1

private theorem Builder.SiteEffects.selects (info : SiteEffects) (site : Site) :
    Selects (keyAt fixed row) site.homes
      (fun i => site.lowerBinding .read (info.bindHome fixed row live (selectSlot (scopedReads layout) layout site.homes op) .read i)) := by
  intro i
  cases live
  · exact .inl rfl
  simp only [SiteEffects.bindHome,SiteEffects.bindSlot,Builder.SiteEffects.withSlot,if_true]
  split <;> try exact .inl rfl
  simp only [Binding.atHome]
  split
  · exact .inr (lookup_home (nameable_of_slot (by assumption)))
  exact .inl rfl

private theorem Builder.SiteEffects.approved (info : SiteEffects) (site : Site) (i : Nat) :
    let j := site.lowerBinding .read (info.bindHome fixed row live (selectSlot true layout site.homes op) .read i)
    j = i ∨ explicitRead op j := by
  cases live
  · exact .inl rfl
  simp only [SiteEffects.bindHome,SiteEffects.bindSlot,Builder.SiteEffects.withSlot,if_true]
  split <;> try exact .inl rfl
  simp only [Binding.atHome]
  split <;> first | exact .inl rfl | exact approved_slot (by assumption)

private theorem assign_reads :
    ∃ r : ReadMap, Selection layout (keyAt fixed row) (assign layout fixed returns row info reachable snapshot ins).homes r ∧
      Approved layout (some ins) r ∧ (assign layout fixed returns row info reachable snapshot ins).lower = r.instruction ins := by
  cases ins <;> try exact ⟨⟨id,id⟩,Selection.identity _ _ (assign_keys _),trivial,rfl⟩
  rename_i op y n
  let site := assign layout fixed returns row info reachable snapshot (.step op y n)
  let active := namedWords fixed row site.homes reachable snapshot op
  let permit := selectWords active layout site.homes
  let binding := info.bindHome fixed row reachable (selectSlot (scopedReads layout) layout site.homes op)
  let word := bindWord fixed row permit
  let r : ReadMap := ⟨fun i => site.lowerBinding .read (binding .read i),wordHome site fixed row permit⟩
  have slots : (fun role i => site.lowerBinding role (binding role i)) = r.operand := by
    funext role i
    cases role <;> first | rfl | exact Builder.SiteEffects.originalHome
  have words : site.lowerWord ∘ word = r.argument := word_lower _
  refine ⟨r,⟨⟨?_,words_type site⟩,assign_keys _,info.selects site,selects_word site⟩,?_,?_⟩
  · intro i
    exact (binding_type site _).trans (congrArg (ReadMap.typeAt layout) Builder.SiteEffects.original)
  · intro yes i
    change _ = _ ∨ explicitRead op _
    simp only [r,binding,yes]
    exact info.approved site i
  change IR.Instruction.step ((op.mapOperands binding word).mapOperands site.lowerBinding site.lowerWord) y n = _
  rw [Operation.mapOperands_comp,slots,words]
  rfl

/-- The frame executes each source instruction at homes selected by its own
    SSA table. All selected homes represent the original value's key. -/
theorem build_assignments (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) : (build d code calls retained).Assignments d.slots.toArray code := by
  intro pc
  rw [Graph.frame_eq,build_sites,Array.getElem?_map,Array.getElem?_mapIdx]
  cases code[pc]? with
  | none => exact ⟨⟨id,id⟩,Selection.identity _ _ (by simp [Representatives]),trivial,rfl⟩
  | some ins =>
    simp only [Option.map_some',Option.getD_some,Option.some.injEq,Graph.key]
    exact assign_reads

theorem build_selects (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) : (build d code calls retained).Selects d.slots.toArray code := by
  intro pc
  obtain ⟨r,sel,_,eq⟩ := build_assignments d code calls retained pc
  exact ⟨r,sel,eq⟩

/-- Every selected read has its declared type in the original frame.
    This law also holds for instructions on a suppressed edge. -/
theorem build_typed_reads (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) (pc : Nat) :
    ∃ r : ReadMap, r.Typed d.slots.toArray ∧ (build d code calls retained).frame[pc]? = code[pc]?.map r.instruction := by
  obtain ⟨r,sel,eq⟩ := build_selects d code calls retained pc
  exact ⟨r,sel.typed,eq⟩

theorem build_reads (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) (pc : Nat) :
    ∃ r : ReadMap, (build d code calls retained).frame[pc]? = code[pc]?.map r.instruction := by
  obtain ⟨r,_,code⟩ := build_typed_reads d code calls retained pc
  exact ⟨r,code⟩

/-- Instructions that identify a lowered child by its bound slots. -/
def windowOp (dst : Option Nat) (first count : Nat) : Core.Op :=
  match dst with
  | some slot => .openSlice slot 0 (.reg first) (.reg count)
  | none => .reverseRange 0 (.reg first) (.reg count)

private theorem assign_child (info : SiteEffects) (fixed : Array Bool) (row : Std.TreeMap Nat Value) (seen : Bool)
    (returns : Core.Instr → List Nat) :
    let op : Core.Op := windowOp dst first count
    (assign layout fixed returns row info seen true (.step op y n)).lower = .step op y n := by
  let op : Core.Op := windowOp dst first count
  let site := assign layout fixed returns row info seen true (.step op y n)
  let named := namedWords fixed row site.homes seen true op
  let available := selectWords named layout site.homes
  let home := fun i => site.homeOf ((valueIn fixed row i).getD .vacant)
  have identity_ (i : Nat) (keep : named → home i = i) :
      site.lowerWord (bindWord fixed row available (.reg i)) = .reg i := by
    simp only [bindWord,available,selectWords]
    split
    · rename_i allowed
      exact congrArg (fun j => (.reg j : Arg)) (keep (Bool.and_eq_true_iff.mp allowed).1)
    · rfl
  have both : named → home first = first ∧ home count = count := by
    cases dst <;> change (seen && home first == first && home count == count) = true → _
    all_goals simp only [Bool.and_eq_true,beq_iff_eq]; exact fun h => ⟨h.1.2,h.2⟩
  let binding := info.bindHome fixed row seen (selectSlot (scopedReads layout) layout site.homes op)
  cases dst
  · change IR.Instruction.step (Operation.reverseRange (binding .update 0).home
      (site.lowerWord (bindWord fixed row available (.reg first))) (site.lowerWord (bindWord fixed row available (.reg count)))) y n = _
    rw [identity_ first (fun h => (both h).1),identity_ count (fun h => (both h).2)]
    cases seen <;> rfl
  rename_i dst
  change IR.Instruction.step (Operation.openSlice (binding .write dst).home (binding .address 0).home
    (site.lowerWord (bindWord fixed row available (.reg first))) (site.lowerWord (bindWord fixed row available (.reg count)))) y n = _
  rw [identity_ first (fun h => (both h).1),identity_ count (fun h => (both h).2)]
  cases seen <;> rfl

/-- The register pair designating a borrowed child keeps its lexical
    identity through allocation, including aliases of by-value inputs. -/
def RetainsCoordinates (src dst : Array Core.Instr) :=
  ∀ (pc : Nat) d i j y n, src[pc]? = some (.step (windowOp d i j) y n) →
    dst[pc]? = some (.step (windowOp d i j) y n)

theorem build_children (some_ : d.childWindows ≠ []) : RetainsCoordinates code (build d code calls retained).frame := by
  intro pc dst i j y n hit
  rw [Graph.frame_eq,build_sites,Array.getElem?_map,Array.getElem?_mapIdx,hit]
  have locked : preserveHome (!d.childWindows.isEmpty) d.body d.slots.toArray pc
      (.step (windowOp dst i j) y n) = true := by
    cases dst <;> simp [preserveHome,windowOp,some_]
  simp only [Option.map_some',locked,assign_child]

private theorem signature_read (pc : Nat) (ins : Core.Instr) (a b : Signatures)
    (same : ∀ name ts args windows yes no, ins = .step (.call name ts args windows) yes no → a.get! name = b.get! name) :
    footprint deferred pc ins returns cleanup a retained = footprint deferred pc ins returns cleanup b retained := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case call name _ _ _ =>
    have eq : a.get! name = b.get! name := same _ _ _ _ _ _ rfl
    simp only [footprint,eq]

/-- The allocated frame depends on the signatures of physical call
    targets. Other declarations may be added, removed or reordered. -/
theorem build_frame_congr (a b : Signatures) (d : Proc) (code : Array Core.Instr) (retained)
    (same : ∀ (pc : Nat) name ts args windows yes no,
      code[pc]? = some (.step (.call name ts args windows) yes no) → a.get! name = b.get! name) :
    (build d code a retained).frame = (build d code b retained).frame := by
  have read (pc : Nat) (h : pc < code.size) (deferred returns cleanup) :
      footprint deferred pc code[pc] returns cleanup a retained = footprint deferred pc code[pc] returns cleanup b retained :=
    signature_read _ _ _ _ fun _ _ _ _ _ _ hit => same pc _ _ _ _ _ _ (Array.getElem?_eq_some_iff.mpr ⟨h,hit⟩)
  simp only [build,Builder.configure,collect,read]
  split <;> rfl

/-- Re-expressing source rows preserves SSA if it preserves snapshot
    homes and the distinction between fixed and provisional literals. -/
theorem build_metadata (d : Proc) (body : Array Line)
    (keys : ∀ pc : Nat, body[pc]?.any (·.keySnapshot) = d.body[pc]?.any (·.keySnapshot))
    (literals : Builder.deferredLiteral {d with body} = Builder.deferredLiteral d)
    (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :
    build {d with body} code calls retained = build d code calls retained := by
  have preserved (children slots) : preserveHome children body slots = preserveHome children d.body slots := by
    funext pc instr
    unfold preserveHome
    split <;> first | exact keys pc | rfl
  simp only [build,preserved,literals]
  rfl

private theorem assign_congr {l r : Array Slot} (types : ReadMap.typeAt l = ReadMap.typeAt r) :
    @assign l = @assign r := by
  have allowed : nameable l = nameable r := by
    funext homes i key
    simp only [nameable,types]
  have words (active) : selectWords active l = selectWords active r := by
    funext homes i key
    simp only [selectWords,allowed]
  have choose (flag) : selectSlot flag l = selectSlot flag r := by
    funext homes op i key
    simp only [selectSlot,types]
  funext fixed rets row info reachable locked ins flag
  simp only [assign,choose,words]

private theorem preserve_congr {l r : Array Slot} (types : ReadMap.typeAt l = ReadMap.typeAt r) :
    preserveHome children body l = preserveHome children body r := by
  have host (i : Nat) : l[i]?.any (fun s => s.ty.hostElement?.isSome) = r[i]?.any (fun s => s.ty.hostElement?.isSome) := by
    have same := congrFun types i
    unfold ReadMap.typeAt at same
    cases a : l[i]? <;> cases b : r[i]? <;> simp_all
  funext pc op
  unfold preserveHome
  split <;> first | rfl | exact host _

/-- The graph depends on a slot's type and initial occupancy, and on the
    declaration's return, cleanup and coordinate-preservation policy. -/
theorem build_layout {d e : Proc}
    (types : ReadMap.typeAt d.slots.toArray = ReadMap.typeAt e.slots.toArray)
    (scope : scopedReads d.slots.toArray = scopedReads e.slots.toArray)
    (entry : d.slots.toArray.map (·.live) = e.slots.toArray.map (·.live))
    (returns : Builder.returned d = Builder.returned e) (release : Builder.cleanup d = Builder.cleanup e)
    (body : d.body = e.body) (params : d.params = e.params) (children : d.childWindows = e.childWindows) :
    build d code calls retained = build e code calls retained := by
  have same : Builder.configure (Builder.deferredLiteral d) d.slots.toArray = Builder.configure (Builder.deferredLiteral e) e.slots.toArray := by
    funext code live ret clean calls kept
    have literals : Builder.deferredLiteral d = Builder.deferredLiteral e := by
      funext pc
      simp only [Builder.deferredLiteral,params,body]
    simp only [Builder.configure,literals,entry]
  simp only [build,same,body,children,preserve_congr types,returns,release]
  simp only [assemble,assign_congr types,scope]

theorem build_fixed (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained)
    (nonempty : 0 < code.size) :
    (build d code calls retained).fixedInputs =
      Builder.unchangedInputs (d.slots.toArray.map (·.live)) (Builder.collect (Builder.deferredLiteral d) code (Builder.active code) (Builder.returned d) (Builder.cleanup d) calls retained).1 := by
  unfold build
  split
  · rename_i empty
    simp_all
  rfl

private theorem assembly_origins : Builder.Origins cfg (assemble layout preserve cfg live returns code calls).values :=
  (Builder.nameValues cfg code.size).1.property

/-- Every sparse name in the emitted table comes from an entry, a
    reaching definition or a provisional join, followed by one shared
    substitution of joins whose incoming edges have the same derivation. -/
theorem build_origins (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained) :
    Builder.Origins (Builder.configuration d code calls retained) (build d code calls retained).values := by
  unfold build
  split
  · refine ⟨.empty,?_⟩
    intro pc i v lookup
    change (#[] : Values)[pc]![i]? = some v at lookup
    rw [Builder.row_lookup] at lookup
    simp [Values.lookup] at lookup
  exact assembly_origins

def Provenance (g : Graph) (cfg : Builder.CFG) :=
  ∀ pc : Nat, RecordedHomes (g.key pc) cfg.effects[pc]!.reads ((g.sites[pc]?.map (·.homes)).getD [])

theorem build_provenance (d : Proc) (code : Array Core.Instr) (calls keep) :
    Provenance (build d code calls keep) (Builder.configuration d code calls keep) := by
  intro pc
  rw [build_sites,Array.getElem?_mapIdx]
  cases code[pc]?
  · simp [RecordedHomes]
  exact reads_from _

end Vive.Core.SSA
