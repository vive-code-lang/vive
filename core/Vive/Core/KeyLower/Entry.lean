-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Ports.Canonical
import Vive.Core.KeyLower.Rechecked
import Vive.Core.SourceScope.Visibility
import Vive.Core.Check.Visibility
import Vive.Core.Check.Names
import Vive.Core.Check.ProcedureNames
import Vive.Core.Disposal.Specialization
import Vive.Core.KeyLower.Reuse
import Vive.Analysis.Reachable
import Vive.Core.Check.ChildParameters

/-! Follow the source entry itself through rechecking a concrete image.
    Its declaration is an ordinary clone among any structural key helpers. -/
namespace Vive.Core.KeyLower
open Check Result

private def Kept (d : Proc) (ps : List Proc) := ∃ e ∈ ps, e = {d with body := e.body}

private theorem pushed (rows : Array Proc) (add : Proc)
    (ok : Kept d rows.toList ∨ add = {d with body := add.body}) : Kept d (rows.push add).toList := by
  rw [Array.push_toList]
  rcases ok with ⟨v,mem,eq⟩ | eq
  · exact ⟨v,List.mem_append.mpr (.inl mem),eq⟩
  · exact ⟨add,List.mem_append.mpr (.inr List.mem_cons_self),eq⟩

private theorem parallel_keeps (run : parallelProviders p headers = .ok q) (h : d ∈ p.procs) : Kept d q.procs := by
  simp only [parallelProviders,pure_bind] at run
  split at run <;> try {cases run; exact ⟨d,h,rfl⟩}
  split at run <;> try {cases run; exact ⟨d,h,rfl⟩}
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨⟨_,rows,added⟩,loop,run⟩ := bind_ok run
  cases run
  have old : Kept d rows.toList := by
    apply forIn_keeps loop (fun s => Kept d s.2.1.toList) (.inr h)
    intro x a b step
    split at step
    · cases step
      refine ⟨_,rfl,fun prev => pushed _ _ (prev.imp_right ?_)⟩
      intro eq; subst x; rfl
    obtain ⟨⟨_,_,_⟩,_,step⟩ := bind_ok step
    cases step
    refine ⟨_,rfl,fun prev => pushed _ _ (prev.imp_right ?_)⟩
    intro eq; subst x; rfl
  obtain ⟨v,mem,eq⟩ := old
  rw [Array.toList_append]
  exact ⟨v,List.mem_append.mpr (.inl mem),eq⟩

private structure PublicAt (name : String) (want : List Port) (d : Proc) : Prop where
  eq : d.name = name
  params : d.params = []
  published : d.isPrivate = false
  plain : (ExclusiveSlices.children d).isEmpty
  shape : DistinctPorts d → ports d = want

private theorem PublicAt.kept (ok : PublicAt name want d) (kept : Kept d qs) :
    ∃ q ∈ qs, PublicAt name want q := by
  obtain ⟨q,mem,shape⟩ := kept
  refine ⟨q,mem,?_⟩
  rw [shape]
  exact ⟨ok.eq,ok.params,ok.published,ok.plain,ok.shape⟩

private theorem scope_keeps (done : ProcedureScope.bind ds stable = .ok scope)
    (hit : d ∈ ds) (published : d.isPrivate = false) : d ∈ scope.procs := by
  have ordered := ProcedureScope.bind_lexical done
  rw [ordered.ordered]
  exact List.mem_map.mpr ⟨d,hit,ordered.public_eq d hit published⟩

private def WillPublish (name : String) (want : List Port) (d : Proc) :=
  ∀ e, Admission.expandInput true d = .ok e → PublicAt name want e

private theorem bound_name (done : Admission.bindBodies p true {} none = .ok bound)
    (h : d ∈ p.procs) (ok : WillPublish name want d) : ∃ d ∈ bound.source.procs, d.name = name ∧ d.params = [] ∧ (DistinctPorts d → ports d = want) := by
  obtain ⟨trace⟩ := Admission.scope_trace done
  obtain ⟨a,ha,ea⟩ := mapM_keeps trace.expand h
  obtain ⟨b,hb,ready⟩ := (ok a ea).kept (parallel_keeps trace.providers ha)
  rw [←trace.rechecked.1] at hb
  obtain ⟨t,member,same⟩ := trace.published _ (scope_keeps trace.bind hb ready.published) (.inr ready.params)
  have key := congrArg Proc.name same
  have size := congrArg Proc.params same
  have unique := congrArg DistinctPorts same
  change DistinctPorts t = DistinctPorts b at unique
  exact ⟨t,member,key.trans ready.eq,size.trans ready.params,fun h => (public_ports same).trans (ready.shape (unique ▸ h))⟩

private theorem declared_shape (rs : List Record) (d : Proc) :
    (Admission.declaredContract rs d).name = d.name ∧ (Admission.declaredContract rs d).params = d.params := by
  unfold Admission.declaredContract
  split <;> exact ⟨rfl,rfl⟩

private theorem bound_distinct {img : ConcreteImage} (ok : img.recheck = .ok checked)
    (done : Admission.bindBodies img.program true {} none = .ok b) (mem : d ∈ b.source.procs) : DistinctPorts d := by
  obtain ⟨_,made⟩ := img.recheck_bodies ok
  obtain ⟨_,issued,same,_⟩ := made.bound
  cases Except.ok.inj (issued.symm.trans done)
  rw [same] at mem
  have slots := Check.declaration_slots_distinct made.declarations mem
  rw [Proc.slots,List.map_append] at slots
  exact (List.pairwise_append.mp slots).1

private theorem checked_name (image : ConcreteImage) (done : image.recheck = .ok checked)
    (hit : d ∈ image.program.procs) (published : WillPublish root want d) :
    ∃ q ∈ checked.procs, q.decl.name = root ∧ q.decl.params = [] ∧ ports q.decl = want := by
  obtain ⟨unit,prepared,rfl⟩ := image.recheck_prepared done
  have contracts := Admission.prepared_contracts prepared
  obtain ⟨bound,got,prepared⟩ := bind_ok prepared
  obtain ⟨body,mem,matched,closed,shape_⟩ := bound_name got hit published
  have shape_ := shape_ (bound_distinct done got mem)
  obtain ⟨⟨_,_⟩,_,prepared⟩ := bind_ok prepared
  cases prepared
  have owned := List.mem_map_of_mem (f := Admission.declaredContract image.program.records) mem
  rw [← contracts] at owned
  obtain ⟨q,found,shape⟩ := List.mem_map.mp owned
  have props := declared_shape image.program.records body
  rw [← shape] at props
  have key_ := congrArg ports shape
  exact ⟨q,found,props.1.trans matched,props.2.trans closed,key_.trans ((declared_ports _ body).trans shape_)⟩

private theorem rescoped_name_params (h : Rescoped a b) :
    a.decl.name = b.decl.name ∧ a.decl.params = b.decl.params := by
  induction h <;> first | assumption | exact ⟨rfl,rfl⟩

private theorem rechecked_entry (image : ConcreteImage) (done : image.recheck = .ok checked)
    (hit : d ∈ image.program.procs) (published : WillPublish root want d)
    (pruned : Pruned checked g) (known : g.findProc? root = some q) : q.decl.params = [] ∧ ports q.decl = want := by
  obtain ⟨r,member,name,params,layout⟩ := checked_name image done hit published
  have eq := findDecl?_named (image.recheck_unique done) member
  obtain ⟨qmem,qname⟩ := findDecl?_member known
  obtain ⟨s,hs,rescoped⟩ := pruned.worker qmem
  obtain ⟨ename,es⟩ := rescoped_name_params rescoped
  have eq2 := findDecl?_named (image.recheck_unique done) hs
  rw [ename,qname,← name,eq] at eq2
  cases Option.some.inj eq2
  have key_ := congrArg (fun q : CheckedProc => ports q.decl) rescoped.unhide
  exact ⟨es.symm.trans params,key_.trans layout⟩

private def argumentTypes (d : Proc) := d.args.map (fun s => s.ty)

private theorem same_first {a b : Proc} (eq : argumentTypes a = argumentTypes b) :
    (ExclusiveSlices.children a).isEmpty = (ExclusiveSlices.children b).isEmpty := by
  unfold ExclusiveSlices.children
  unfold argumentTypes at eq
  cases h : a.args <;> cases k : b.args <;> simp [h,k] at eq
  · rfl
  · obtain ⟨same,_⟩ := eq
    simp only [List.takeWhile,same]
    split <;> rfl

private structure CloneShape (name : String) (source d : Proc) : Prop where
  symbol : d.name = name
  params : d.params = []
  local_ : d.nativeLeaf = none
  types : argumentTypes d = argumentTypes source
  layout : declaredPorts d = declaredPorts source

private theorem clone_shape (run : clone p names fallback ⟨root,[]⟩ root key = .ok d)
    (found : p.procedure root = .ok q) (leaf : q.decl.nativeLeaf = none) (empty : q.decl.params = []) :
    CloneShape root q.decl d := by
  unfold clone at run
  obtain ⟨_,ok,run⟩ := bind_ok run
  cases Except.ok.inj (ok.symm.trans found)
  simp only [leaf,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at run
  split at run
  · rename_i spec repr
    cases run
    refine ⟨rfl,empty,rfl,rfl,?_⟩
    simp only [declaredPorts,repr,Option.elim_some,remap_ports]
    rfl
  rename_i absent
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases run
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · simp [argumentTypes,empty,List.map_map,Function.comp_def,Disposal.subst_empty]
  simp [declaredPorts,ports,port,empty,List.map_map,Function.comp_def,Disposal.subst_empty]

private theorem stages (h : StagedResults.expand d = .ok r) (ok : PublicAt name want d) :
    PublicAt name want r ∧ r.valueInputs = d.valueInputs := by
  simp only [StagedResults.expand,pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h
  all_goals refine ⟨⟨ok.eq,ok.params,ok.published,?_,ok.shape⟩,rfl⟩
  all_goals first | exact ok.plain | rw [same_first (b := d) (by simp [argumentTypes,List.map_map,Function.comp_def])]; exact ok.plain

private theorem public_inputs (h : ValueInputs.recheck d = .ok r) (ok : PublicAt name want d) : PublicAt name want r := by
  unfold ValueInputs.recheck at h
  split at h
  · exact (stages h ok).1
  unfold ValueInputs.expand at h
  obtain ⟨_,made,h⟩ := bind_ok h
  obtain ⟨valid,_⟩ := stages made ok
  simp only [pure_bind] at h
  split at h
  · cases h; exact valid
  split at h <;> try contradiction
  split at h <;> try contradiction
  have ports_ := copied_ports h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact ⟨valid.eq,valid.params,valid.published,valid.plain,fun unique => (ports_ unique).trans (valid.shape unique)⟩

private theorem map_public (spec : MapSpec) (name origin loc source : String) :
    PublicAt name (mapPorts spec) { (spec.elaborate name origin loc false) with sourceName := source } := by
  have eq := map_ports spec name origin loc false true
  refine ⟨?_,?_,?_,?_,fun _ => eq⟩
  all_goals cases hp : spec.inPlace <;> simp only [MapSpec.elaborate,MapSpec.procedure,Id.run,hp,Bool.false_eq_true,↓reduceIte]
  all_goals rfl

private theorem expand_after (shape : CloneShape root source d) (plain : (ExclusiveSlices.children source).isEmpty) :
    WillPublish root (declaredPorts source) { d with isPrivate := false } := by
  let pub := { d with isPrivate := false }
  have original : PublicAt root (ports pub) pub := ⟨shape.symbol,shape.params,rfl,(same_first (a := pub) shape.types).trans plain,fun _ => rfl⟩
  have goal : declaredPorts pub = declaredPorts source := shape.layout
  rw [←goal]
  intro t made
  change Admission.expandInput true pub = .ok t at made
  simp only [Admission.expandInput,↓reduceIte] at made
  cases repr : pub.byteMap <;> simp only [repr] at made
  · simp only [declaredPorts,repr,Option.elim_none,ite_self]
    exact public_inputs (of_mapError made) original
  rename_i spec
  split at made
  · rename_i flag
    cases made
    simpa [declaredPorts,flag] using original
  rename_i flag
  cases made
  simp only [declaredPorts,repr,flag,Bool.false_eq_true,↓reduceIte,Option.elim_some]
  rw [←original.eq]
  exact map_public spec _ _ _ _

private def mark (s : _root_.Std.HashSet String) (d : Proc) :=
  if d.isPrivate && (d.nativeLeaf.isNone || d.nativeLeaf matches some (.linked _)) then
    s.insert d.name else s

private theorem marked (ds : List Proc) (s : _root_.Std.HashSet String) (d : Proc)
    (priv : d.isPrivate) (here : d.nativeLeaf = none) (mem : s.contains d.name ∨ d ∈ ds) :
    (ds.foldl mark s).contains d.name := by
  induction ds generalizing s with
  | nil => simpa using mem
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    rcases mem with got | mem
    · left
      unfold mark
      split <;> split <;> first | exact got | exact _root_.Std.HashSet.mem_insert.mpr (.inr got)
    rcases List.mem_cons.mp mem with rfl | mem
    · left; simp [mark,priv,here]
    · right; exact mem

private theorem published (ds : List Proc) (d : Proc) (mem : d ∈ ds) (leaf : d.nativeLeaf = none) :
    (if (ds.foldl mark {}).contains d.name then { d with isPrivate := false } else d) =
      { d with isPrivate := false } := by
  cases h : d.isPrivate
  · split
    · rfl
    · rw [← h]
  · simp [marked ds {} d h leaf (.inr mem)]

private theorem assigned_root (all : List ProcInstance) (name : Nat → String) (root : String)
    (member : (⟨root,[]⟩ : ProcInstance) ∈ all) :
    ((⟨root,[]⟩ : ProcInstance),root) ∈ all.mapIdx fun k i => (i,if i == ⟨root,[]⟩ then root else name k) := by
  obtain ⟨n,h,eq⟩ := List.mem_iff_getElem.mp member
  apply List.mem_iff_getElem.mpr
  refine ⟨n,by simpa,?_⟩
  simp [eq]

private theorem build_target (built : ConcreteImage.build p root all wanted = .ok image)
    (exists_ : (⟨root,[]⟩ : ProcInstance) ∈ all) (found : p.procedure root = .ok q)
    (local_ : q.decl.nativeLeaf = none) (mono : q.decl.params = []) (plain : (ExclusiveSlices.children q.decl).isEmpty) :
    ∃ d ∈ image.program.procs, WillPublish root (declaredPorts q.decl) d := by
  obtain ⟨workers,each,rest⟩ := bind_ok built
  obtain ⟨d,mem,made⟩ := mapM_keeps each (assigned_root all _ _ exists_)
  have shape := clone_shape made found local_ mono
  obtain ⟨helpers,_,done⟩ := bind_ok rest
  cases done
  refine ⟨_,List.mem_append.mpr (.inl ?_),expand_after shape plain⟩
  exact List.mem_map.mpr ⟨d,mem,published workers d mem shape.local_⟩

private theorem concrete_root (ok : concreteInstances p root = .ok all) (found : p.procedure root = .ok q) :
    q.decl.params = [] ∧ (⟨root,[]⟩ : ProcInstance) ∈ all := by
  simp only [concreteInstances,found] at ok
  obtain ⟨_,first,ok⟩ := bind_ok ok
  cases Except.ok.inj first
  split at ok
  · rename_i empty
    have run : p.reachableInstances root = .ok all := ok
    obtain ⟨_,reach,_⟩ := Analysis.Reachable.reachableFromRoots_exact run
    exact ⟨by simpa using empty,(reach _).mpr (.root List.mem_cons_self)⟩
  · contradiction

/-- Both reuse and rechecking keep the root's empty parameter list.
    An original local callable has no pending exclusive child argument. -/
theorem entry_parameters (ran : Checked.reachableNamed p root = .ok (g,named))
    (found : p.procedure root = .ok q) (local_ : q.decl.nativeLeaf = none)
    (plain : (ExclusiveSlices.children q.decl).isEmpty) (picked : g.findProc? root = some t) :
    t.decl.params = [] := by
  obtain ⟨all,known,reuse | ⟨wanted,image,checked,built,round,pruned⟩⟩ := reachableNamed_origin ran
  · obtain ⟨_,_,worker⟩ := sourceGraph_workers reuse
    exact reusable_parameters (worker _ (findDecl?_member picked).1).2
  obtain ⟨empty,member⟩ := concrete_root known found
  obtain ⟨d,hit,stable⟩ := build_target built member found local_ empty plain
  exact (rechecked_entry image round hit stable pruned picked).1

/-- Selecting an admitted local entry yields a concrete root, even when
    specialization introduces helpers or rechecks a reconstructed image. -/
theorem checked_entry_parameters (checked : check program = .ok p) (body : p.findProc? root = some q)
    (local_ : q.decl.nativeLeaf = none) (ran : Checked.reachableNamed p root = .ok (g,named))
    (picked : g.findProc? root = some t) : t.decl.params = [] := by
  have found : p.procedure root = .ok q := by rw [Checked.procedure,body]; rfl
  exact entry_parameters ran found local_ (check_noChildren checked q (findDecl?_member body).1) picked

/-- Forcing a host specialization binds precisely its source root’s
    ordered formal names, types and incoming occupancy. A byte map
    supplies the fixed signature of its descriptor. -/
theorem forced_ports (ran : lowerKeys p root = .ok g) (found : p.findProc? root = some q)
    (local_ : q.decl.nativeLeaf = none) (plain : (ExclusiveSlices.children q.decl).isEmpty)
    (picked : g.findProc? root = some t) : ports t.decl = declaredPorts q.decl := by
  have original : p.procedure root = .ok q := by rw [Checked.procedure,found]; rfl
  obtain ⟨all,known,run⟩ := bind_ok ran
  obtain ⟨output,made,done⟩ := bind_ok run
  cases done
  rcases lowerInstances_build made with ⟨bad,_⟩|⟨_,img,_,built,again,cut⟩
  · contradiction
  obtain ⟨empty,in_⟩ := concrete_root known original
  obtain ⟨d,mem,stable⟩ := build_target built in_ original local_ empty plain
  exact (rechecked_entry img again mem stable cut picked).2

theorem checked_ports (checked : check src = .ok p) (root : p.findProc? name = some q)
    (local_ : q.decl.nativeLeaf = none) (lower : lowerKeys p name = .ok g) (picked : g.findProc? name = some t) :
    ports t.decl = ports q.decl := by
  have mem := (findDecl?_member root).1
  exact (forced_ports lower root local_ (check_noChildren checked q mem) picked).trans (Ports.accepted checked mem)

theorem selected_ports (checked : check src = .ok p) (root : p.findProc? name = some q)
    (local_ : q.decl.nativeLeaf = none) (selected : p.reachableNamed name = .ok (g,named)) (picked : g.findProc? name = some t) :
    ports t.decl = ports q.decl := by
  have found : p.procedure name = .ok q := by rw [Checked.procedure,root]; rfl
  obtain ⟨all,known,reuse | ⟨_,image,_,built,again,cut⟩⟩ := reachableNamed_origin selected
  · obtain ⟨_,_,worker⟩ := sourceGraph_workers reuse
    obtain ⟨mem,decl⟩ := findDecl?_member picked
    have old := findDecl?_named (check_unique checked) (worker t mem).1
    rw [decl] at old
    cases Option.some.inj (old.symm.trans root)
    rfl
  have mem := (findDecl?_member root).1
  obtain ⟨empty,member⟩ := concrete_root known found
  obtain ⟨d,hit,stable⟩ := build_target built member found local_ empty (check_noChildren checked q mem)
  exact (rechecked_entry image again hit stable cut picked).2.trans (Ports.accepted checked mem)

end Vive.Core.KeyLower
