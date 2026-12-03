-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Rechecked
import Vive.Core.SourceScope.Visibility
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

private theorem lower_keeps (done : ExclusiveSlices.lowerProc records scope ids edits names pairs bound d = .ok group)
    (simple : (ExclusiveSlices.children d).isEmpty) : Kept d group.members := by
  simp only [ExclusiveSlices.lowerProc,pure_bind,simple,↓reduceIte] at done
  split at done
  · contradiction
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨body,_,done⟩ := bind_ok done
  cases done
  exact ⟨_,List.mem_cons_self,rfl⟩

private theorem slices_keep (done : ExclusiveSlices.lower p headers external packageName retain = .ok (q,workers,authored,edits))
    (h : d ∈ p.procs) (simple : (ExclusiveSlices.children d).isEmpty) : Kept d q.procs := by
  simp only [ExclusiveSlices.lower,pure_bind] at done
  split at done
  · obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨groups,run,done⟩ := bind_ok done
    cases done
    obtain ⟨g,mem,got⟩ := mapM_keeps run h
    obtain ⟨v,inside,eq⟩ := lower_keeps (of_mapError got) simple
    exact ⟨v,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨g,mem,inside⟩)),eq⟩
  · cases done
    exact ⟨d,h,rfl⟩

private structure PublicAt (name : String) (d : Proc) : Prop where
  eq : d.name = name
  params : d.params = []
  published : d.isPrivate = false
  plain : (ExclusiveSlices.children d).isEmpty

private theorem PublicAt.kept (ok : PublicAt name d) (kept : Kept d qs) :
    ∃ q ∈ qs, PublicAt name q := by
  obtain ⟨q,mem,shape⟩ := kept
  refine ⟨q,mem,?_⟩
  rw [shape]
  exact ⟨ok.eq,ok.params,ok.published,ok.plain⟩

private theorem scope_keeps (done : ProcedureScope.bind ds stable = .ok scope)
    (hit : d ∈ ds) (published : d.isPrivate = false) : d ∈ scope.procs := by
  have ordered := ProcedureScope.bind_lexical done
  rw [ordered.ordered]
  exact List.mem_map.mpr ⟨d,hit,ordered.public_eq d hit published⟩

private def Named (name : String) (procs : List Proc) :=
  ∃ d ∈ procs, d.name = name ∧ d.params = []

private theorem cons_named {q : Proc} (h : Named n rows ∨ (q.name = n ∧ q.params = [])) : Named n (q::rows) := by
  rcases h with ⟨x,mem,rest⟩ | exact_
  · exact ⟨x,List.mem_cons_of_mem _ mem,rest⟩
  · exact ⟨q,List.mem_cons_self,exact_⟩

private theorem float_private (ok : floatImplementations scope d = .ok vs) : d.isPrivate = true := by
  unfold floatImplementations at ok
  obtain ⟨param,get,_⟩ := bind_ok ok
  by_cases yes : d.isPrivate = true
  · exact yes
  have pass := of_mapError (show Except.mapError _ _ = .ok _ from get)
  obtain ⟨_,_,pass⟩ := bind_ok pass
  simp [yes] at pass
  contradiction

private def WillPublish (name : String) (d : Proc) :=
  ∀ e, Admission.expandInput true d = .ok e → PublicAt name e

private theorem bound_name (done : Admission.bindBodies p true {} none = .ok bound)
    (h : d ∈ p.procs) (ok : WillPublish name d) : Named name bound.source.procs := by
  unfold Admission.bindBodies at done
  obtain ⟨xs,mapped,done⟩ := bind_ok done
  obtain ⟨a,ha,ea⟩ := mapM_keeps mapped h
  have ready := ok a ea
  obtain ⟨joined,join,done⟩ := bind_ok done
  obtain ⟨b,hb,ready⟩ := ready.kept (parallel_keeps join ha)
  obtain ⟨⟨lowered,_,authored,_⟩,lower,done⟩ := bind_ok done
  obtain ⟨v,hv,ready⟩ := ready.kept (slices_keep lower hb ready.plain)
  obtain ⟨scope,binds,done⟩ := bind_ok done
  have present := scope_keeps binds hv ready.published
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨locals,loop,done⟩ := bind_ok done
  have inside : Named name locals := by
    apply forIn_keeps loop (Named name) (.inr present)
    intro d prev out made
    split at made
    · obtain ⟨variants,generated,made⟩ := bind_ok made
      have private_ := float_private generated
      obtain ⟨next,add,made⟩ := bind_ok made
      cases made
      refine ⟨next,rfl,?_⟩
      rintro (existing | rfl)
      · apply forIn_inv add (Named name) existing
        intro x _ from_ out hold pushed
        cases pushed
        exact cons_named (.inl hold)
      · rw [ready.published] at private_; contradiction
    · repeat' first | obtain ⟨_,_,made⟩ := bind_ok made | split at made
      all_goals cases made
      all_goals refine ⟨_,rfl,fun prev => cons_named (prev.imp_right ?_)⟩
      all_goals intro eq; subst d; exact ⟨ready.eq,ready.params⟩
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases authored <;> (repeat' obtain ⟨_,_,done⟩ := bind_ok done) <;> cases done <;> simpa [Named] using inside

private theorem declared_shape (rs : List Record) (d : Proc) :
    (Admission.declaredContract rs d).name = d.name ∧ (Admission.declaredContract rs d).params = d.params := by
  unfold Admission.declaredContract
  split <;> exact ⟨rfl,rfl⟩

private theorem checked_name (image : ConcreteImage) (done : image.recheck = .ok checked)
    (hit : d ∈ image.program.procs) (published : WillPublish root d) :
    ∃ q ∈ checked.procs, q.decl.name = root ∧ q.decl.params = [] := by
  obtain ⟨unit,prepared,rfl⟩ := image.recheck_prepared done
  have contracts := Admission.prepared_contracts prepared
  obtain ⟨bound,got,prepared⟩ := bind_ok prepared
  obtain ⟨body,mem,matched,closed⟩ := bound_name got hit published
  obtain ⟨⟨_,_⟩,_,prepared⟩ := bind_ok prepared
  cases prepared
  have owned := List.mem_map_of_mem (f := Admission.declaredContract image.program.records) mem
  rw [← contracts] at owned
  obtain ⟨q,found,shape⟩ := List.mem_map.mp owned
  have props := declared_shape image.program.records body
  rw [← shape] at props
  exact ⟨q,found,props.1.trans matched,props.2.trans closed⟩

private theorem rescoped_name_params (h : Rescoped a b) :
    a.decl.name = b.decl.name ∧ a.decl.params = b.decl.params := by
  induction h <;> first | assumption | exact ⟨rfl,rfl⟩

private theorem rechecked_entry (image : ConcreteImage) (done : image.recheck = .ok checked)
    (hit : d ∈ image.program.procs) (published : WillPublish root d)
    (pruned : Pruned checked g) (known : g.findProc? root = some q) : q.decl.params = [] := by
  obtain ⟨r,member,name,params⟩ := checked_name image done hit published
  have eq := findDecl?_named (image.recheck_unique done) member
  obtain ⟨qmem,qname⟩ := findDecl?_member known
  obtain ⟨s,hs,rescoped⟩ := pruned.worker qmem
  obtain ⟨ename,es⟩ := rescoped_name_params rescoped
  have eq2 := findDecl?_named (image.recheck_unique done) hs
  rw [ename,qname,← name,eq] at eq2
  cases Option.some.inj eq2
  exact es.symm.trans params

private def argumentTypes (d : Proc) := d.args.map (fun s => s.ty)

private theorem scope_shape (d : Proc) :
    let s := ValueInputs.bodyScope d
    s.params = d.params ∧ s.nativeLeaf = d.nativeLeaf ∧ argumentTypes s = argumentTypes d := by
  simp only [ValueInputs.bodyScope,Id.run,argumentTypes]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨rfl,rfl,?_⟩
    simp [List.map_map,Function.comp_def]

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
  expanded : d.byteMap = none → d.valueInputs = []

private theorem clone_shape (run : clone p names fallback ⟨root,[]⟩ root key = .ok d)
    (found : p.procedure root = .ok q) (leaf : q.decl.nativeLeaf = none) (empty : q.decl.params = []) :
    CloneShape root q.decl d := by
  obtain ⟨params,native,types⟩ := scope_shape q.decl
  rw [leaf] at native
  rw [empty] at params
  unfold clone at run
  obtain ⟨_,ok,run⟩ := bind_ok run
  cases Except.ok.inj (ok.symm.trans found)
  simp only [native,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at run
  split at run
  · cases run
    exact ⟨rfl,params,rfl,types,fun eq => by cases eq⟩
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases run
  refine ⟨rfl,rfl,rfl,?_,fun _ => rfl⟩
  rw [← types]
  simp [argumentTypes,List.map_map,Function.comp_def,Disposal.subst_empty]

private theorem stages (h : StagedResults.expand d = .ok r) (ok : PublicAt name d) :
    PublicAt name r ∧ r.valueInputs = d.valueInputs := by
  simp only [StagedResults.expand,pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h
  all_goals refine ⟨⟨ok.eq,ok.params,ok.published,?_⟩,rfl⟩
  all_goals first | exact ok.plain | rw [same_first (b := d) (by simp [argumentTypes,List.map_map,Function.comp_def])]; exact ok.plain

private theorem map_public (spec : MapSpec) (name origin loc source : String) :
    PublicAt name { (spec.elaborate name origin loc false) with sourceName := source } := by
  cases hp : spec.inPlace <;> simp only [MapSpec.elaborate,MapSpec.procedure,Id.run,hp,Bool.false_eq_true,↓reduceIte]
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

private theorem expand_after (shape : CloneShape root source d) (plain : (ExclusiveSlices.children source).isEmpty) :
    WillPublish root { d with isPrivate := false } := by
  let pub := { d with isPrivate := false }
  have original : PublicAt root pub := ⟨shape.symbol,shape.params,rfl,(same_first (a := pub) shape.types).trans plain⟩
  intro t made
  change Admission.expandInput true pub = .ok t at made
  simp only [Admission.expandInput,↓reduceIte] at made
  split at made
  · rename_i spec hm
    split at made
    · cases made; exact original
    · cases made
      rw [← shape.symbol]
      exact map_public spec _ _ _ _
  · rename_i no
    have empty : pub.valueInputs = [] := shape.expanded no
    have value := of_mapError (show Except.mapError _ _ = .ok _ from made)
    obtain ⟨r,build,value⟩ := bind_ok value
    obtain ⟨ready,vals⟩ := stages build original
    rw [empty] at vals
    simp [vals] at value
    cases value; exact ready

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
    ∃ d ∈ image.program.procs, WillPublish root d := by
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
  exact rechecked_entry image round hit stable pruned picked

/-- Selecting an admitted local entry yields a concrete root, even when
    specialization introduces helpers or rechecks a reconstructed image. -/
theorem checked_entry_parameters (checked : check program = .ok p) (body : p.findProc? root = some q)
    (local_ : q.decl.nativeLeaf = none) (ran : Checked.reachableNamed p root = .ok (g,named))
    (picked : g.findProc? root = some t) : t.decl.params = [] := by
  have found : p.procedure root = .ok q := by rw [Checked.procedure,body]; rfl
  exact entry_parameters ran found local_ (check_noChildren checked q (findDecl?_member body).1) picked

end Vive.Core.KeyLower
