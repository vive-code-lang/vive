-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Permissions.Proof
import ViveProofs.Packages.Loaded
import ViveProofs.Packages.Selection
import ViveProofs.Packages.BankWrites.Sharing
import Vive.Core.Typing.Contracts
import ViveProofs.Packages.Grants
import ViveProofs.Packages.Grants.Order
import ViveProofs.Packages.OwnerReads
import ViveProofs.Packages.Loans

/-! VC-012. The package producer publishes a checked body and a
    calling contract for each row admitted by the Core checker. -/
namespace ViveProofs.Packages.Publication
open Vive.Core Vive.Compiler.Package
open Admission (Snapshot)

abbrev Units := List Vive.Compiler.Package.Unit

def effects (g : Checked) (dependencies : Units) :=
  let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
  EffectPlan.build g (InputPlan.analyze g) {lookup := fun n k => (known[n]?).getD (CallSummary.unknown k)}

def header (source : Proc) := {Admission.header source with location := source.location}

def mark (hidden : Bool) (d : Proc) := if hidden then {d with isPrivate := true} else d

def markBody (hidden : Bool) (q : CheckedProc) := {q with decl := mark hidden q.decl}

def unbound (g : Checked) (q : CheckedProc) (n : String) : Bool :=
  !q.decl.params.isEmpty && (externalBindings (callbackGraph g)).contains n

def uncertain (g : Checked) (q : CheckedProc) (n : String) (r : CallRestrictions) : Bool :=
  unbound g q n || (!q.decl.params.isEmpty && r.nativeTypes.pending.get.contains n)

/-- For open selections, publish only the inputs preserved independently
    of any later implementation. Closed selections keep their full list. -/
def policyReads (g : Checked) (n : String) (pending : Bool) (slot : α → Nat) (reads : List α) :=
  if pending then reads.filter fun r =>
    unconditionalInput (p := g) {} n (slot r)
  else reads

theorem mem_policyReads {slot : α → Nat} :
    r ∈ policyReads g n pending slot reads ↔ r ∈ reads ∧
      (pending → unconditionalInput (p := g) {} n (slot r)) := by
  cases pending <;> simp [policyReads]

structure ABI (producer selected : Checked) (n : String) (q : CheckedProc) (a : LinkedWorker) : Prop where
  symbol : a.symbol = workerSymbol producer.records q ⟨n,[]⟩
  ordered : Grants.Ordered a.grants
  grants : ∀ k, k ∈ a.grants ↔ Grants.Requires (callbackGraph selected) n k
  banks : a.banks ↔ Environment.Requires (callbackGraph selected) n 0
  writes : ∀ i, i ∈ a.byteBankWrites ↔ BankWrites.Required selected selected.proceduresByName
    (let g := callbackGraph selected
     let banked := fun k => ((environment g).getD k 0).testBit 0
     let choices := bankedChoices g (externalBindings g) banked
     fun k => banked k || choices.contains k) n i
  fp : a.fp ↔ Environment.Requires (callbackGraph selected) n 1
  clobbersFP : a.clobbersFP ↔ Environment.Requires (callbackGraph selected) n 4
  parallel : a.parallel ↔ Environment.Requires (callbackGraph selected) n 2
  retained : a.retained = (InputPlan.analyze selected).getD n []
  readOnly : a.readOnly = policyReads selected n (unbound selected q n) id
    (scalarPermissions selected selected.proceduresByName[n]! a.retained)
  ownerReads : a.ownerReads = policyReads selected n (unbound selected q n) (·.position)
    (StorageInputs.permissions ({} : StorageInputs.Reader selected) selected.proceduresByName[n]!)
  withoutDestinations : a.withoutDestinations =
    StorageInputs.requirements selected.proceduresByName[n]! ({} : StorageInputs.Reader selected).loans
  conditionalReads : a.conditionalReads? = ({} : StorageInputs.Reader selected).reviews.get[n]?
  mayFault : ∃ r, (callbackGraph selected).callRestrictions [] .noFault = .ok r ∧
    a.mayFault = (r.blocked.contains n || unbound selected q n)
  safe : ∃ r, (callbackGraph selected).callRestrictions [] .concurrent = .ok r ∧
    a.workerSafe = (!r.blocked.contains n && !uncertain selected q n r)
  isolated : ∃ r, (callbackGraph selected).callRestrictions [] .isolated = .ok r ∧
    a.isolated = (!r.blocked.contains n && !uncertain selected q n r)

def permitted (a : LinkedWorker) : CallPolicy → Bool
  | .noFault => !a.mayFault
  | .concurrent => a.workerSafe
  | .isolated => a.isolated

/-- Each positive promise holds on the selected policy graph. For a
    concrete worker every permission from that graph is published. -/
theorem ABI.permissions (abi : ABI p g n q a) (policy : CallPolicy) :
    ∃ r, (callbackGraph g).callRestrictions [] policy = .ok r ∧
      (permitted a policy → !r.blocked.contains n) ∧
      (q.decl.params.isEmpty → permitted a policy = !r.blocked.contains n) := by
  cases policy
  case' noFault => obtain ⟨r,ran,h⟩ := abi.mayFault
  case' concurrent => obtain ⟨r,ran,h⟩ := abi.safe
  case' isolated => obtain ⟨r,ran,h⟩ := abi.isolated
  all_goals
    refine ⟨r,ran,?_,?_⟩
    · simp [permitted,h]
      exact fun allowed _ => allowed
    · intro concrete
      simp [permitted,h,uncertain,unbound,concrete]

/-- Each advertised owner permission comes from the checked input and
    the same whole-place review that admits an explicit read. -/
theorem ABI.owner (abi : ABI p g n q a) (published : r ∈ a.ownerReads) :
    let worker := g.proceduresByName[n]!
    ∃ s, worker.decl.args[r.position]? = some s ∧ s.live ∧ s.ty.owns ∧
      !StorageInputs.exclusive worker.decl s ∧ StorageInputs.ReadPlan (.indexed g) worker r.position := by
  rw [abi.ownerReads,mem_policyReads] at published
  exact StorageInputs.published published.1

/-- Admissible substitutions satisfy the inferred storage conditions
    at the published worker's input. -/
theorem ABI.ownerConditions (abi : ABI p g n q a) (grant : r ∈ a.ownerReads)
    (args : List Ty)
    (ok : ∀ i ∈ r.withoutDestinations, ∀ t, args[i]? = some t → Storage.ArenaFree g.records t) :
    Loans.Holds g args (g.proceduresByName[n]!.decl.name,some r.position) := by
  rw [abi.ownerReads,mem_policyReads] at grant
  exact Loans.published_holds grant.1 ok

/-- A generic worker's mandatory conditions include its private reads. -/
theorem ABI.requiredConditions (abi : ABI p g n q a) (generic : !g.proceduresByName[n]!.decl.params.isEmpty)
    (ok : Loans.Satisfies g.records args a.withoutDestinations) :
    Loans.Holds g args (g.proceduresByName[n]!.decl.name,none) := by
  rw [abi.withoutDestinations] at ok
  exact Loans.mandatory_holds generic ok

structure Describes (p g : Checked) (deps : Units) (hidden : Bool) (source : Proc) (q : CheckedProc)
    (without : Bool) (needs : List Requirements.Use) (m : Member) : Prop where
  signature : m.signature = mark hidden (header source)
  body : m.body = some (Body.pack (markBody hidden q))
  abi : ABI p g source.name q m.abi
  refusal : m.withoutRefusal = without
  requirements : m.requirements = needs
  effect : m.effects = some ((effects g deps).published source.name m.abi.symbol)
  calls : ∃ storage, storageUses p (callbackGraph g) = .ok storage ∧
    m.calls = calls q ++ (storage.getD source.name ([],[])).1 ∧ m.storage = (storage.getD source.name ([],[])).2 ∧
    m.storageTypes? = storageTypes? q.decl ∧
    m.callTypes? = callTypes? q ∧
    m.methodSites? = if m.abi.grants.isEmpty then none else methodSites? q p.methods
  retained : m.retained = m.abi.retained
  fault : m.mayFault = m.abi.mayFault
  safe : m.workerSafe = m.abi.workerSafe

theorem described {get : DescribeMember} (ran : describeMember p deps names = .ok get) :
    ∃ selected, publicationGraph p = .ok selected ∧ ∀ source q without needs,
      Describes p selected deps false source q without needs (get source q without needs (SavedFrame.capture q)) := by
  obtain ⟨g,selected,more⟩ := Result.bind_ok ran
  obtain ⟨_,writes,more⟩ := Result.bind_ok more
  obtain ⟨_,computed,more⟩ := Result.bind_ok more
  obtain ⟨_,cleanup,more⟩ := Result.bind_ok more
  obtain ⟨policies,permitted,done⟩ := Result.bind_ok more
  obtain ⟨faults,safety,isolation⟩ := Checked.callPolicies_ok permitted
  cases done
  refine ⟨g,selected,fun source q without needs => ⟨rfl,rfl,?_,rfl,rfl,rfl,⟨_,cleanup,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  exact ⟨rfl,Grants.ordered _,fun k => (Grants.ordered_mem _).trans (Grants.originGrants_iff computed),Environment.environment_iff _ _ _,
    fun _ => BankWrites.required_iff writes,Environment.environment_iff _ _ _,Environment.environment_iff _ _ _,
    Environment.environment_iff _ _ _,rfl,rfl,rfl,rfl,rfl,⟨policies.faults,faults,rfl⟩,
    ⟨policies.workers,safety,rfl⟩,⟨policies.isolation,isolation,rfl⟩⟩

def FromRow (s : Snapshot) (g : Checked) (deps : Units) (hidden : Std.HashSet String) (row : Admission.Row) (m : Member) :=
  let source := row.member
  Describes s.checked g deps (hidden.contains source.signature.name) source.signature source.checked
    source.withoutRefusal (s.requirements.getD source.signature.name []) m

theorem FromRow.name (h : FromRow snap g deps hidden row m) : m.signature.name = row.member.signature.name := by
  rw [h.signature,mark]
  split <;> rfl

theorem marked {snap : Snapshot} {get : DescribeMember}
    (good : ∀ source q w needs, Describes snap.checked g deps false source q w needs (get source q w needs (SavedFrame.capture q))) :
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

theorem published {get : DescribeMember} (checked : checkPackage program env memo = .ok s)
    (ok : describeMember s.checked deps (s.rows.map (·.member.signature.name)) s.selected = .ok get) :
    ∃ g, Published s g deps hidden (s.rows.map (publishRow get hidden s.requirements)) := by
  unfold describeMember at ok
  rw [selected_graph checked] at ok
  obtain ⟨graph,selected,good⟩ := described ok
  refine ⟨graph,selected,by simp,?_,?_,?_⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun row _ => (marked good (row := row)).name)
  · intro m hit
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨row,mem,marked good⟩
  · exact fun row hit => ⟨_,List.mem_map.mpr ⟨row,hit,rfl⟩,marked good⟩

/-- Admission attaches source and data bindings to procedures only. -/
theorem declarations (p : Program) (symbols origins) :
    let q := admissionProgram (bindData p symbols) origins
    q.records = p.records ∧ q.bindings = p.bindings := by
  unfold admissionProgram
  split <;> cases symbols <;> exact ⟨rfl,rfl⟩

/-- Disposer resolution can change only a cleanup target. The ordered
    declarations, including the bytes of every empty value, stay intact. -/
theorem bound_disposers (p : Program) (imports : List Record) :
    ∃ rebind : Record → Record, bindDisposers p imports = {p with records := p.records.map rebind} ∧
      ∀ r, {rebind r with disposer := r.disposer} = r ∧
        (r.disposer.bind StorageProvider.worker? = none → rebind r = r) := by
  unfold bindDisposers
  simp only [Id.run]
  split
  · refine ⟨_,rfl,?_⟩
    intro r
    cases r.disposer.bind StorageProvider.worker? <;> simp
  · exact ⟨id,by simp,fun _ => ⟨rfl,fun _ => rfl⟩⟩

theorem bound_procs (p : Program) (imports : List Record) :
    (bindDisposers p imports).procs = p.procs := by
  obtain ⟨_,eq,_⟩ := bound_disposers p imports
  rw [eq]

theorem data_source {p : Program} (mem : d ∈ (bindData p symbols).procs) :
    ∃ src ∈ p.procs, ∃ locals, d = {src with locals} := by
  cases symbols
  · exact ⟨d,mem,d.locals,rfl⟩
  simp only [bindData] at mem
  obtain ⟨src,hit,eq⟩ := List.mem_map.mp mem
  refine ⟨src,hit,?_⟩
  split at eq <;> cases eq <;> exact ⟨_,rfl⟩

structure ImageRows (s : Snapshot) (lib : Admission.Imports) (image : Vive.Compiler.Package.Unit) : Prop where
  records : image.records = s.checked.records.filter ((Std.HashSet.ofList (image.headers.filterMap (·.file))).contains ·.origin)
  slices : image.slices = s.slices
  residents : image.residents = s.checked.residentEdits.filter (fun (n,_) => (lib.residents.lookup n).isNone)
  methods : image.methods = publishMethods s.checked.methods lib.methods
  choices : ∃ calls, closedChoices s.checked image.members = .ok (image.choices?,calls)

/-- The producer's members and their contracts arise from the same
    successful call of the ordinary checker on the supplied declarations. -/
theorem admitted_image (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      let program := preparedSource source.program combined symbols origins
      checkPackage program imported_ (packageMemo identity (previous.openRows program.records)) = .ok s ∧
      Published s graph [combined] hidden product.image.members ∧ ImageRows s imported_ product.image := by
  obtain ⟨combined,merged,more⟩ := Result.bind_ok ran
  obtain ⟨⟨source,headers⟩,parsed,more⟩ := Result.bind_ok more
  obtain ⟨lib,imports,more⟩ := Result.bind_ok more
  obtain ⟨s,safe,done⟩ := Result.bind_ok more
  obtain ⟨_,describes,more⟩ := Result.bind_ok done
  obtain ⟨_,observed,done⟩ := Result.bind_ok more
  dsimp only at observed
  split at observed <;> obtain ⟨_,_,more⟩ := Result.bind_ok observed
  all_goals
    obtain ⟨⟨_,calls⟩,choices,more⟩ := Result.bind_ok more
    obtain ⟨_,_,last⟩ := Result.bind_ok more
    cases Except.ok.inj last
    simp only [Vive.Compiler.Package.publicationRows_eq] at done choices
    cases done
    obtain ⟨graph,rows⟩ := published safe describes (hidden := hidden)
    exact ⟨combined,source,headers,lib,s,graph,merged,parsed,rfl,imports,safe,rows,rfl,rfl,rfl,rfl,calls,choices⟩

theorem admitted (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      let program := preparedSource source.program combined symbols origins
      checkPackage program imported_ (packageMemo identity (previous.openRows program.records)) = .ok s ∧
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
  let updated := fun (m : Member) =>
    let q := p.proceduresByName[m.signature.name]!
    describe m.signature q m.withoutRefusal m.requirements (SavedFrame.capture q)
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
