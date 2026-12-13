-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Names
import ViveProofs.Packages.Image
import ViveProofs.Packages.Enumeration
import ViveProofs.Compiler.ByteLiterals.Intern

/-! VC-012/020. Each installed procedure comes from the advertised
    member with that name. The first available body wins across diamond
    dependencies. With no supplied body, the caller links its provider's
    ABI and checked refusal contract. -/
namespace ViveProofs.Packages.Loaded
open Vive.Core Vive.Compiler.Package
open ViveProofs.Compiler.ByteLiterals (Pool relocate finalPool intern_eq)

abbrev Units := List Vive.Compiler.Package.Unit
abbrev members (units : Units) := units.flatMap (·.members)
abbrev candidates (xs : List Member) (n : String) := xs.filter (·.signature.name == n)

theorem signature (xs : List Member) (n : String) :
    (retainedMember? xs n).map Member.signature = ((candidates xs n).head?).map Member.signature := by
  unfold retainedMember? Member.retain?
  cases (candidates xs n).head? <;> rfl

theorem definition (xs : List Member) (n : String) :
    (retainedMember? xs n).bind Member.body = (candidates xs n).findSome? Member.body := by
  unfold retainedMember? Member.retain? candidates
  cases xs.filter (·.signature.name == n) <;> rfl

theorem effect (xs : List Member) (n : String) :
    (retainedMember? xs n).bind Member.effects = (candidates xs n).findSome? Member.effects := by
  unfold retainedMember? Member.retain? candidates
  cases xs.filter (·.signature.name == n) <;> rfl

private theorem origin (hit : retainedMember? xs n = some m) : m.signature.name = n ∧ n ∈ xs.map (·.signature.name) := by
  have key := signature xs n
  rw [hit] at key
  cases picked : (candidates xs n).head? with
  | none => rw [picked] at key; contradiction
  | some source =>
    rw [picked] at key
    have same : m.signature = source.signature := Option.some.inj key
    have found : source ∈ candidates xs n := by
      cases items : candidates xs n <;> simp_all
    obtain ⟨member,matched⟩ := List.mem_filter.mp found
    exact ⟨by rw [same]; exact eq_of_beq matched,List.mem_map.mpr ⟨source,member,eq_of_beq matched⟩⟩

theorem retained (ran : coalesce units = .ok img) :
    (m ∈ img.members ∧ m.signature.name = n) ↔ retainedMember? (members units) n = some m := by
  rw [(coalesce_exact ran).2,List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,_,hit⟩,rfl⟩
    rw [(origin hit).1]; exact hit
  · intro hit
    obtain ⟨same,mem⟩ := origin hit
    exact ⟨⟨n,(mem_eraseDups _ _).mpr mem,hit⟩,same⟩

theorem source_signature (merged : coalesce us = .ok u) (hit : m ∈ u.members) :
    ∃ v ∈ us, ∃ n ∈ v.members, m.signature = n.signature := by
  have selected := (retained merged).mp ⟨hit,rfl⟩
  have same := signature (members us) m.signature.name
  rw [selected] at same
  obtain ⟨n,first,eq⟩ := Option.map_eq_some'.mp same.symm
  have inside := List.mem_of_mem_head? (Option.mem_def.mpr first)
  obtain ⟨v,source,member⟩ := List.mem_flatMap.mp (List.mem_filter.mp inside).1
  exact ⟨v,source,n,member,eq.symm⟩

theorem imported_signatures (out : Vive.Compiler.Package.imported [img] = .ok env) :
    env.members.map Admission.Member.signature = img.members.map Vive.Compiler.Package.Member.signature := by
  unfold Vive.Compiler.Package.imported at out
  obtain ⟨_,_,out⟩ := Result.bind_ok out
  cases Except.ok.inj out
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
  rfl

theorem lookup (ran : coalesce units = .ok img) :
    img.members.find? (·.signature.name == n) = retainedMember? (members units) n := by
  cases got : img.members.find? (·.signature.name == n) with
  | some m =>
    symm
    exact (retained ran).mp ⟨List.mem_of_find?_eq_some got,by simpa using List.find?_some got⟩
  | none =>
    cases hit : retainedMember? (members units) n with
    | none => rfl
    | some m =>
      obtain ⟨mem,same⟩ := (retained ran).mpr hit
      exact (List.find?_eq_none.mp got m mem (by simp [same])).elim

abbrev signatures (img : Vive.Compiler.Package.Unit) := SSA.signatures (img.members.map Member.signature)

def opaqueWorker (m : Member) (sigs : SSA.Signatures) :=
  let leaf := NativeLeaf.linked ⟨m.abi,m.withoutRefusal⟩
  CheckedProc.ofCode {m.signature with nativeLeaf := some leaf} #[] #[] #[] sigs

def opened (sigs : SSA.Signatures) (m : Member) := m.body.elim (opaqueWorker m sigs) (·.open sigs)

def restored (img : Vive.Compiler.Package.Unit) (pool : Pool) (m : Member) := relocate pool (opened (signatures img) m)

private theorem name (m : Member) (img : Vive.Compiler.Package.Unit) (pool : Pool) :
    (restored img pool m).decl.name = m.workerName := by
  unfold restored opened Member.workerName
  cases m.body <;> rfl

def image (img : Vive.Compiler.Package.Unit) (methods : MethodTable) : Checked :=
  { records := img.records, procs := img.members.map (opened (signatures img))
    methods, residentEdits := img.residents }

def literalPool (img : Vive.Compiler.Package.Unit) := finalPool (image img [])

def validate (rs : List Record) := Check.checkDeclarations {records := rs,procs := []} (concreteImage := true)

/-- Pure linker projection over a successfully coalesced unit. -/
theorem project (merged : coalesce units = .ok img) :
    link units = (validate img.records >>= fun _ =>
      (mergeMethods [img]).map (fun methods => ByteLiterals.intern (image img methods))) := by
  unfold link Vive.Compiler.Package.Unit.link
  simp only [merged,bind,Except.bind,linkedImports,imported,validate,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases Check.checkDeclarations {records := img.records,procs := []} (concreteImage := true) <;> try rfl
  cases mergeMethods [img] <;> simp only [pure,Except.pure,Except.map,List.map_map]
  rfl

theorem validated (linked : link units = .ok g) (merged : coalesce units = .ok img) :
    ∃ rs, validate img.records = .ok rs := by
  rw [project merged] at linked
  obtain ⟨_,ok,_⟩ := Result.bind_ok linked
  exact ⟨_,ok⟩

structure Bundle (units : Units) (out : Checked) (img : Vive.Compiler.Package.Unit) (pool : Pool) : Prop where
  combined : coalesce units = .ok img
  members : out.procs = img.members.map (restored img pool)
  records : out.records = img.records
  literals : out.byteData = pool
  residents : out.residentEdits = img.residents
  coEntries : out.coEntries = []
  methods : mergeMethods [img] = .ok out.methods

theorem supplied (ran : link units = .ok graph) (merged : coalesce units = .ok img) :
    Bundle units graph img (literalPool img) := by
  rw [project merged] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases selected : mergeMethods [img] with
  | error e => rw [selected] at ran; contradiction
  | ok ms =>
    rw [selected] at ran
    have eq : graph = ByteLiterals.intern (image img ms) := (Except.ok.inj ran).symm
    rw [eq,intern_eq]
    refine ⟨merged,?_,rfl,rfl,rfl,rfl,selected⟩
    simp only [image,List.map_map]
    rfl

theorem linked (ran : link units = .ok graph) : ∃ img pool, Bundle units graph img pool := by
  obtain ⟨img,chosen,_⟩ := Result.bind_ok ran
  exact ⟨_,_,supplied ran chosen⟩

namespace Bundle
variable (h : Bundle units graph img pool)
include h

theorem identity {m : Member} (hit : m ∈ img.members) : (restored img pool m).decl.name = m.signature.name :=
  (name m img pool).trans ((coalesce_names h.combined).aligned _ hit)

theorem find (n : String) : graph.findProc? n = (retainedMember? (Loaded.members units) n).map (restored img pool) := by
  have pass (xs : List Member) (within : xs ⊆ img.members) :
      (xs.map (restored img pool)).find? (·.decl.name == n) = (xs.find? (·.signature.name == n)).map (restored img pool) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have key := h.identity (within List.mem_cons_self)
      have next := ih (fun _ m => within (List.mem_cons_of_mem a m))
      rw [List.map_cons,List.find?_cons,List.find?_cons,key]
      cases a.signature.name == n <;> simp only [next] <;> rfl
  rw [Checked.findProc?_eq,h.members,pass _ (by simp),lookup h.combined]

theorem body (hit : (candidates (Loaded.members units) n).findSome? Member.body = some b) :
    graph.findProc? n = some (relocate pool (b.open (signatures img))) := by
  rw [←definition,Option.bind_eq_some] at hit
  obtain ⟨m,found,supplied⟩ := hit
  rw [h.find,found]
  simp [restored,opened,supplied]

theorem installed (found : retainedMember? (Loaded.members units) n = some m)
    (none_ : (candidates (Loaded.members units) n).findSome? Member.body = none) :
    graph.findProc? n = some (relocate pool (opaqueWorker m (signatures img))) := by
  rw [←definition,found] at none_
  change m.body = none at none_
  rw [h.find,found]
  simp [restored,opened,none_]

end Bundle

private theorem sites (pool : Pool) (q : CheckedProc) : (relocate pool q).callSites = q.callSites := rfl
private theorem flags (pool : Pool) (q : CheckedProc) : localFlags (relocate pool q) = localFlags q := rfl

theorem relocated (kept : Image.Preserved q r) (pool : Pool) :
    Image.Preserved (relocate pool q) (relocate pool r) := by
  refine ⟨?_,kept.allocation,kept.cleanup,kept.occupied,kept.forgets,kept.faults,?_,?_⟩
  · simp only [relocate,kept.declaration]
  · rw [sites,sites,kept.sites]
  · rw [flags,flags,kept.flags]

/-- The first supplied packed body is the one opened by the linker.
    Relocation assigns the shared literal indices of this link. -/
theorem roundtrip (ran : link units = .ok output)
    (selected : (candidates (members units) n).findSome? Member.body = some (Body.pack q)) :
    ∃ installed, output.findProc? n = some installed ∧ Image.Preserved (relocate output.byteData q) installed := by
  obtain ⟨img,pool,loaded⟩ := linked ran
  refine ⟨_,loaded.body selected,?_⟩
  rw [loaded.literals]
  exact relocated (Image.roundtrip _ _) pool

/-- An object-only member uses the recorded provider identity and
    refusal fact, and carries the header's declared callback. -/
theorem opaque_link (ran : link units = .ok graph) (found : retainedMember? (members units) n = some m)
    (none_ : (candidates (members units) n).findSome? Member.body = none) :
    ∃ q, graph.findProc? n = some q ∧ q.decl.name = n ∧
      q.decl.nativeLeaf = some (.linked ⟨m.abi,m.withoutRefusal⟩) ∧ q.callSites = .ok m.signature.callback.toList := by
  obtain ⟨img,pool,h⟩ := linked ran
  exact ⟨_,h.installed found none_,(origin found).1,rfl,rfl⟩

end ViveProofs.Packages.Loaded
