-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loaded
import ViveProofs.Packages.BankWrites.Sharing
import Vive.Core.Typing.Contracts
import ViveProofs.Packages.Grants
import ViveProofs.Packages.Grants.Order

/-! VC-012. The package producer publishes a checked body and a
    calling contract for each row admitted by the Core checker. -/
namespace ViveProofs.Packages.Publication
open Vive.Core Vive.Compiler.Package

structure Snapshot where
  checked : Checked
  requirements : Requirements.Table
  rows : List Admission.Row
  slices : List SliceInterface

abbrev Consumer (α) := Checked → Requirements.Table → List Admission.Row → List SliceInterface → α

def Snapshot.consume (finish : Consumer α) (s : Snapshot) :=
  finish s.checked s.requirements s.rows s.slices

private theorem map_bind (x : Result α) (f : α → Result β) (g : β → γ) :
    (x >>= f).map g = (x >>= fun a => (f a).map g) := by cases x <;> rfl

private theorem map_ite (b : Prop) [Decidable b] (x y : Result α) (f : α → β) :
    (if b then x else y).map f = if b then x.map f else y.map f := by split <;> rfl

private theorem map_pure (x : α) (f : α → β) : (pure x : Result α).map f = pure (f x) := rfl

theorem consume (finish : Consumer α) :
    checkPackage p imports memo finish = (checkPackage p imports memo Snapshot.mk).map (Snapshot.consume finish) := by
  unfold checkPackage Admission.checkBindings
  simp only [map_bind,map_ite,map_pure,Snapshot.consume]

theorem snapshot (ran : checkPackage p imports memo finish = .ok result) :
    ∃ s, checkPackage p imports memo Snapshot.mk = .ok s ∧ s.consume finish = result := by
  rw [consume] at ran
  cases h : checkPackage p imports memo Snapshot.mk with
  | error e => rw [h] at ran; contradiction
  | ok s => rw [h] at ran; exact ⟨s,rfl,Except.ok.inj ran⟩

abbrev Units := List Vive.Compiler.Package.Unit

def effects (g : Checked) (dependencies : Units) :=
  let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
  EffectPlan.build g (InputPlan.analyze g) {lookup := fun n k => (known[n]?).getD (CallSummary.unknown k)}

def header (source : Proc) := {Admission.header source with location := source.location}

def mark (hidden : Bool) (d : Proc) := if hidden then {d with isPrivate := true} else d

def markBody (hidden : Bool) (q : CheckedProc) := {q with decl := mark hidden q.decl}

structure ABI (producer selected : Checked) (n : String) (q : CheckedProc) (a : LinkedWorker) : Prop where
  symbol : a.symbol = workerSymbol producer.records q ⟨n,[]⟩
  ordered : Grants.Ordered a.grants
  grants : ∀ k, k ∈ a.grants ↔ Grants.Requires selected n k
  banks : a.banks ↔ Environment.Requires selected n 0
  writes : ∀ i, i ∈ a.byteBankWrites ↔ BankWrites.Required selected selected.proceduresByName
    (fun k => ((environment selected).getD k 0).testBit 0) n i
  fp : a.fp ↔ Environment.Requires selected n 1
  parallel : a.parallel ↔ Environment.Requires selected n 2
  retained : a.retained = (InputPlan.analyze selected).getD n []
  readOnly : a.readOnly = scalarPermissions selected selected.proceduresByName[n]! a.retained
  mayFault : ∃ r, selected.callRestrictions [] .noFault = .ok r ∧ a.mayFault = r.blocked.contains n
  safe : ∃ r, selected.callRestrictions [] .concurrent = .ok r ∧ a.workerSafe = !r.blocked.contains n
  isolated : ∃ r, selected.callRestrictions [] .isolated = .ok r ∧ a.isolated = !r.blocked.contains n

structure Describes (p g : Checked) (deps : Units) (hidden : Bool) (source : Proc) (q : CheckedProc)
    (without : Bool) (needs : List Requirements.Use) (m : Member) : Prop where
  signature : m.signature = mark hidden (header source)
  body : m.body = some (Body.pack (markBody hidden q))
  abi : ABI p g source.name q m.abi
  refusal : m.withoutRefusal = without
  requirements : m.requirements = needs
  effect : m.effects = some ((effects g deps).published source.name m.abi.symbol)
  calls : m.calls = calls q
  retained : m.retained = m.abi.retained
  fault : m.mayFault = m.abi.mayFault
  safe : m.workerSafe = m.abi.workerSafe

theorem described {get : DescribeMember} (ran : describeMember p deps names = .ok get) :
    ∃ selected, publicationGraph p = .ok selected ∧ ∀ source q without needs,
      Describes p selected deps false source q without needs (get source q without needs) := by
  obtain ⟨g,selected,more⟩ := Result.bind_ok ran
  obtain ⟨_,writes,more⟩ := Result.bind_ok more
  obtain ⟨_,computed,more⟩ := Result.bind_ok more
  obtain ⟨faulty,faults,more⟩ := Result.bind_ok more
  obtain ⟨unsafe_,safety,more⟩ := Result.bind_ok more
  obtain ⟨isolated,isolation,done⟩ := Result.bind_ok more
  cases done
  refine ⟨g,selected,fun source q without needs => ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact ⟨rfl,Grants.ordered _,fun k => (Grants.ordered_mem _).trans (Grants.originGrants_iff computed),Environment.environment_iff _ _ _,
    fun _ => BankWrites.required_iff writes,Environment.environment_iff _ _ _,Environment.environment_iff _ _ _,
    rfl,rfl,⟨faulty,faults,rfl⟩,
    ⟨unsafe_,safety,rfl⟩,⟨isolated,isolation,rfl⟩⟩

def FromRow (s : Snapshot) (g : Checked) (deps : Units) (hidden : Std.HashSet String) (row : Admission.Row) (m : Member) :=
  let source := row.member
  Describes s.checked g deps (hidden.contains source.signature.name) source.signature source.checked
    source.withoutRefusal (s.requirements.getD source.signature.name []) m

theorem FromRow.name (h : FromRow snap g deps hidden row m) : m.signature.name = row.member.signature.name := by
  rw [h.signature,mark]
  split <;> rfl

private theorem marked {snap : Snapshot} {get : DescribeMember}
    (good : ∀ source q w needs, Describes snap.checked g deps false source q w needs (get source q w needs)) :
    FromRow snap g deps hidden row (publishRow get hidden snap.requirements row) := by
  let a := row.member
  obtain ⟨sig,body,abi,w,req,effect,calls,retained,fault,safe⟩ :=
    good a.signature a.checked a.withoutRefusal (snap.requirements.getD a.signature.name [])
  unfold FromRow publishRow
  dsimp only
  cases hidden.contains row.member.signature.name <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact ⟨sig,body,abi,w,req,effect,calls,retained,fault,safe⟩
  · refine ⟨?_,?_,abi,w,req,effect,calls,retained,fault,safe⟩
    · dsimp only; rw [sig]; rfl
    · dsimp only; rw [body]; rfl

structure Published (s : Snapshot) (g : Checked) (deps : Units) (hidden : Std.HashSet String)
    (members : List Member) : Prop where
  selected : publicationGraph s.checked = .ok g
  count : members.length = s.rows.length
  names : members.map (·.signature.name) = s.rows.map (·.member.signature.name)
  fromSource : ∀ m ∈ members, ∃ row ∈ s.rows, FromRow s g deps hidden row m
  toImage : ∀ row ∈ s.rows, ∃ m ∈ members, FromRow s g deps hidden row m

theorem published {get : DescribeMember} (s : Snapshot)
    (ok : describeMember s.checked deps (s.rows.map (·.member.signature.name)) = .ok get) :
    ∃ g, Published s g deps hidden (s.rows.map (publishRow get hidden s.requirements)) := by
  obtain ⟨graph,selected,good⟩ := described ok
  refine ⟨graph,selected,by simp,?_,?_,?_⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun row _ => (marked good (row := row)).name)
  · intro m hit
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨row,mem,marked good⟩
  · exact fun row hit => ⟨_,List.mem_map.mpr ⟨row,hit,rfl⟩,marked good⟩

structure ImageRows (s : Snapshot) (lib : Admission.Imports) (image : Vive.Compiler.Package.Unit) : Prop where
  records : image.records = s.checked.records.filter ((Std.HashSet.ofList (image.headers.filterMap (·.file))).contains ·.origin)
  slices : image.slices = s.slices
  residents : image.residents = s.checked.residentEdits.filter (fun (n,_) => (lib.residents.lookup n).isNone)
  methods : image.methods = publishMethods s.checked.methods lib.methods

/-- The producer's members and their contracts arise from the same
    successful call of the ordinary checker on the supplied declarations. -/
theorem admitted_image (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      checkPackage (admissionProgram source.program origins edits) imported_
        (packageMemo identity (.ofList previous) refine_) Snapshot.mk = .ok s ∧
      Published s graph [combined] hidden product.image.members ∧ ImageRows s imported_ product.image := by
  obtain ⟨combined,merged,more⟩ := Result.bind_ok ran
  obtain ⟨⟨source,headers⟩,parsed,more⟩ := Result.bind_ok more
  obtain ⟨lib,imports,more⟩ := Result.bind_ok more
  obtain ⟨_,checked,done⟩ := Result.bind_ok more
  obtain ⟨s,safe,eq⟩ := snapshot checked
  rw [←eq] at done
  obtain ⟨_,describes,more⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  obtain ⟨graph,rows⟩ := published s describes (hidden := hidden)
  exact ⟨combined,source,headers,lib,s,graph,merged,parsed,rfl,imports,safe,rows,rfl,rfl,rfl,rfl⟩

theorem admitted (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      checkPackage (admissionProgram source.program origins edits) imported_
        (packageMemo identity (.ofList previous) refine_) Snapshot.mk = .ok s ∧
      Published s graph [combined] hidden product.image.members := by
  obtain ⟨c,v,hs,lib,s,g,merged,parsed,headers,imported_,checked,rows,_⟩ := admitted_image ran
  exact ⟨c,v,hs,lib,s,g,merged,parsed,headers,imported_,checked,rows⟩

def offered (hidden : Std.HashSet String) (row : Admission.Row) :=
  markBody (hidden.contains row.member.signature.name) row.member.checked

def firstBody (units : Units) (name : String) :=
  (Loaded.candidates (Loaded.members units) name).findSome? Member.body

private theorem firstBody_append (xs ys : Units) (n : String) :
    firstBody (xs ++ ys) n = (firstBody xs n).or (firstBody ys n) := by
  simp only [firstBody,Loaded.candidates,Loaded.members,List.flatMap_append,List.filter_append,List.findSome?_append]

/-- When this producer supplies the first definition, the ordinary
    package linker restores its checked frame under the shared pool. -/
theorem Published.restored {img : Vive.Compiler.Package.Unit}
    (pub : Published s g deps hidden img.members) (m : n ∈ img.members.map (·.signature.name))
    (before : firstBody prev n = none) (linked : link (prev ++ img :: rest) = .ok graph) :
    ∃ row ∈ s.rows, ∃ member ∈ img.members, FromRow s g deps hidden row member ∧ member.signature.name = n ∧
      ∃ live, graph.findProc? n = some live ∧ Image.Preserved
        (Compiler.ByteLiterals.relocate graph.byteData (offered hidden row)) live := by
  obtain ⟨w,hit,name⟩ := List.mem_map.mp m
  have grouped : w ∈ Loaded.candidates img.members n := List.mem_filter.mpr ⟨hit,by simp [name]⟩
  cases eq : Loaded.candidates img.members n with
  | nil => simp [eq] at grouped
  | cons first tail =>
    have found : first ∈ Loaded.candidates img.members n := by rw [eq]; simp
    obtain ⟨mem,key⟩ := List.mem_filter.mp found
    obtain ⟨row,used,stored⟩ := pub.fromSource first mem
    have packed : first.body = some (Body.pack (offered hidden row)) := stored.body
    refine ⟨row,used,first,mem,stored,eq_of_beq key,Loaded.roundtrip linked ?_⟩
    change firstBody (prev ++ img :: rest) n = _
    rw [firstBody_append,before,show img :: rest = [img] ++ rest from rfl,firstBody_append]
    have chosen : firstBody [img] n = some (Body.pack (offered hidden row)) := by
      simp only [firstBody,Loaded.members,List.flatMap_cons,List.flatMap_nil,List.append_nil,eq]
      simp [packed]
    rw [chosen]
    rfl

def Refreshes (p g : Checked) (deps : Units) (previous updated : Member) :=
  ∃ body, p.findProc? previous.signature.name = some body ∧
    Describes p g deps false previous.signature body previous.withoutRefusal previous.requirements updated

structure Refreshed (before after : Vive.Compiler.Package.Unit) (deps : Units) (p g : Checked) : Prop where
  linked : link (before :: deps) = .ok p
  selected : publicationGraph p = .ok g
  metadata : {after with members := before.members} = before
  names : after.members.map (·.signature.name) = before.members.map (·.signature.name)
  produced : ∀ m ∈ before.members, ∃ value ∈ after.members, Refreshes p g deps m value
  inputs : ∀ value ∈ after.members, ∃ m ∈ before.members, Refreshes p g deps m value

private theorem resolved (ran : link (unit :: deps) = .ok p) (hit : m ∈ unit.members) :
    ∃ body, p.findProc? m.signature.name = some body := by
  have name : m.signature.name ∈ p.procs.map (·.decl.name) := by
    rw [(link_exact ran).1,procedureNames,mem_eraseDups]
    exact List.mem_map.mpr ⟨m,List.mem_flatMap.mpr ⟨unit,List.mem_cons_self,hit⟩,rfl⟩
  simpa [Checked.findProc?_eq,←Option.isSome_iff_exists] using name

theorem refreshed (ran : refresh unit deps = .ok result) : ∃ p g, Refreshed unit result deps p g := by
  obtain ⟨p,linked,more⟩ := Result.bind_ok ran
  obtain ⟨describe,marked,done⟩ := Result.bind_ok more
  obtain ⟨g,selected,good⟩ := described marked
  let updated := fun (m : Member) => describe m.signature p.proceduresByName[m.signature.name]! m.withoutRefusal m.requirements
  have row (m : Member) := good m.signature p.proceduresByName[m.signature.name]! m.withoutRefusal m.requirements
  have matches_ (m : Member) (hit : m ∈ unit.members) : Refreshes p g deps m (updated m) := by
    obtain ⟨body,read⟩ := resolved linked hit
    refine ⟨_,?_,row m⟩
    rw [Std.HashMap.getElem!_eq_get!_getElem?,Typing.Contracts.indexed,read]
    rfl
  cases done
  refine ⟨p,g,linked,selected,rfl,?_,?_,?_⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro m _
    have eq := congrArg Proc.name (row m).signature
    exact eq
  · exact fun m hit => ⟨updated m,List.mem_map.mpr ⟨m,hit,rfl⟩,matches_ m hit⟩
  · intro m hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨x,mem,matches_ x mem⟩

end ViveProofs.Packages.Publication
