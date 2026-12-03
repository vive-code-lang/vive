-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Inputs
import Vive.Core.Check.Declared.Origins
import ViveProofs.Packages.Loaded

/-! A typed cache key fixes the entire check of a worker with named
    callees in a fixed record environment. Declaration checking confines
    local formal origins to the argument prefix. Published dependency
    signatures have already been stripped of their implementation locals. -/
namespace ViveProofs.Cost.Cache
open Vive.Core Admission
open Diagnostics.Cache (key)
open ViveProofs.Packages

def Public (d : Proc) := Reads.frame d = Reads.raw (header d)

theorem described_public (h : Typing.Described rs d) : Public d := by
  have named : Reads.named d := by
    apply List.all_eq_true.mpr
    intro s mem
    apply List.all_eq_true.mpr
    intro n hit
    simpa using (h s mem).names n hit
  simp [Public,Reads.frame,named]

private theorem exported (d : Proc) (h : Bool) : Public (Publication.mark h (Publication.header d)) := by
  unfold Public Reads.frame
  split <;> try rfl
  cases h <;> simp only [Publication.mark,Publication.header,Bool.false_eq_true,↓reduceIte]
  all_goals simp only [Reads.raw,header,List.map_map]; rfl

def Exported (u : Vive.Compiler.Package.Unit) := ∀ m ∈ u.members, Public m.signature

theorem product_exports (done : Request.produce r prev f = .ok p) : Exported p.image := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,publication⟩ := Publication.admitted done
  intro m mem
  obtain ⟨_,_,describes⟩ := publication.fromSource m mem
  rw [describes.signature]
  exact exported _ _

def Supplied (r : Request) := ∀ u ∈ r.dependencies, Exported u

private theorem combined (ok : ∀ u ∈ deps, Exported u) (ran : Vive.Compiler.Package.coalesce deps = .ok img) :
    Exported img := by
  intro m mem
  have take_ := (Loaded.retained ran).mp ⟨mem,rfl⟩
  have same := Loaded.signature (Loaded.members deps) m.signature.name
  rw [take_] at same
  obtain ⟨source,at_,eq⟩ := Option.map_eq_some'.mp same.symm
  have chosen := List.mem_of_mem_head? (Option.mem_def.mpr at_)
  have found := (List.mem_filter.mp chosen).1
  obtain ⟨u,here,source_⟩ := List.mem_flatMap.mp found
  rw [←eq]
  exact ok u here source source_

private theorem headers (out : Vive.Compiler.Package.imported [img] = .ok env) :
    env.members.map Member.signature = img.members.map Vive.Compiler.Package.Member.signature := by
  unfold Vive.Compiler.Package.imported at out
  obtain ⟨_,_,out⟩ := Result.bind_ok out
  cases Except.ok.inj out
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
  rfl

private theorem given (supplied : Supplied r) (ok : Request.prepare r = .ok job) :
    ∀ d ∈ job.env.members.map Member.signature, Public d := by
  obtain ⟨img,ran,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Result.bind_ok ok
  obtain ⟨env,import_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  rw [headers import_]
  intro d m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  exact combined supplied ran x mem

structure Context (c : Bodies) : Prop where
  names : ∀ n, c.callees[n]! = (findDecl? c.program.procs Proc.name n).getD default
  headers : ∀ d ∈ c.program.procs, Public d

theorem context (supplied : Supplied r) (ok : Request.prepare r = .ok j) : Context j.batch := by
  obtain ⟨_,decls,valid⟩ := bound_records (binding ok [] plain)
  refine ⟨?_,?_⟩
  · intro n
    rw [←Std.HashMap.get!_eq_getElem!]
    exact Reads.indexed (Job.unique ok) n
  intro d mem
  change d ∈ j.bound.source.procs at mem
  rw [decls] at mem
  rcases List.mem_append.mp mem with local_ | imported_
  · exact described_public (Check.declaration_origins valid local_)
  · exact given supplied ok _ imported_

private theorem hit (got : findDecl? ds Proc.name n = some d) : d ∈ ds ∧ d.name = n := by
  rw [findDecl?_eq] at got
  exact ⟨List.mem_of_find?_eq_some got,by simpa using List.find?_some got⟩

private theorem requested_name (ctx : Context a) (ne : n ≠ "") (m : String) (same : (entry a m).1.name = n) : m = n := by
  change a.callees[m]!.name = n at same
  rw [ctx.names] at same
  cases e : findDecl? a.program.procs Proc.name m <;> rw [e] at same
  · exact (ne same.symm).elim
  · exact (hit e).2.symm.trans same

private theorem callee (left : Context a) (right : Context b) (ne : n ≠ "") (h : entry a n = entry b n) :
    (Check.findProc a.program n).map Reads.frame = (Check.findProc b.program n).map Reads.frame := by
  have same : header a.callees[n]! = header b.callees[n]! := congrArg Prod.fst h
  rw [left.names,right.names] at same
  unfold Check.findProc
  cases x : findDecl? a.program.procs Proc.name n <;> cases y : findDecl? b.program.procs Proc.name n <;>
    simp only [x,y,Option.getD_some,Option.getD_none] at same
  · rfl
  · have name := (hit y).2
    exact (ne (name.symm.trans (congrArg Proc.name same.symm))).elim
  · have name := (hit x).2
    exact (ne (name.symm.trans (congrArg Proc.name same))).elim
  · rename_i d e
    change Except.ok (Reads.frame d) = Except.ok (Reads.frame e)
    rw [left.headers _ (hit x).1,right.headers _ (hit y).1,same]

def Named (code : Array Instr) := ∀ ins ∈ code, Reads.target ins ≠ some ""

theorem Frame.typed (left : Context a) (right : Context b) (named : Named x.code) (old : Planned x) (new : Planned y)
    (records : a.program.records = b.program.records) (same : key a x = key b y) : Frame a b x y := by
  have code : x.code = y.code := congrArg Inputs.code same
  have input : x.input = y.input := by
    have body : x.decl = y.decl := congrArg Inputs.decl same
    have scope : x.scope = y.scope := congrArg Inputs.body same
    simp [Body.input,body,scope]
  have called (ins) (mem : ins ∈ x.code) n (eq : Reads.target ins = some n) : n ≠ "" := by
    rintro rfl
    exact named _ mem eq
  have pair (ins) (mem : ins ∈ x.code) n (eq : Reads.target ins = some n) : entry a n = entry b n :=
    requested (requested_name left (called _ mem _ eq)) code (congrArg Inputs.calls same) mem eq
  refine ⟨input,code,records,fun ins mem n eq => callee left right (called _ mem _ eq) (pair _ mem _ eq),?_⟩
  have claims := congrArg Inputs.preserved same
  rw [demand_eq _ old,demand_eq _ new,←code] at claims
  rw [←input,←code]
  apply Policy.choices_eq claims
  intro n ts args pos neg mem
  exact congrArg Prod.snd (pair _ mem n rfl)

theorem Preserves.typed (left : Context a) (right : Context b) (named : Named x.code) (old : Planned x) (new : Planned y)
    (records : a.program.records = b.program.records) (same : key a x = key b y) : Preserves a b x y := by
  have decl : x.decl = y.decl := congrArg Inputs.decl same
  have flag : external x = external y := by unfold external; rw [decl]
  by_cases hdr : external x
  · exact .inl ⟨hdr,flag ▸ hdr⟩
  · exact .inr ⟨hdr,flag ▸ hdr,Frame.typed left right named old new records same⟩

def Matches (old new : Job) (saved : Archive) :=
  ∀ y, .ok y ∈ new.batch.resolved → selected (.ofList saved) new.batch y →
    ∀ x, Earlier old y.decl.name x → Named x.code ∧ key old.batch x = key new.batch y

theorem Matches.hits (ok : Matches prior current prev) (a : Context prior.batch) (b : Context current.batch)
    (records : prior.batch.program.records = current.batch.program.records) : Hits prior current prev := by
  intro _ y in_ kept x old
  have mem := (List.of_mem_zip in_).2
  obtain ⟨names,same⟩ := ok y mem kept x old
  rw [Job.batch,Diagnostics.Cache.resolved] at mem
  obtain ⟨d,member_,ran⟩ := List.mem_map.mp mem
  exact Preserves.typed a b names (earlier_planned old) (earlier_planned ⟨d,member_,rfl,ran⟩) records same

/-- Equality of the typed keys of selected hits suffices in packages
    with named calls, public dependency headers and the same records.
    Other workers can be added, deleted and replaced freely. -/
theorem typed_edit (h : History s prev) (supplied : Supplied s) (next : Supplied r)
    (before : s.prepare = .ok prior) (after : r.prepare = .ok curr)
    (records : prior.batch.program.records = curr.batch.program.records) (keys : Matches prior curr prev) (f : Refine) :
    (r.produce prev f).map result = (r.produce [] f).map result :=
  local_edit h before after (keys.hits (context supplied before) (context next after) records) f

end ViveProofs.Cost.Cache
