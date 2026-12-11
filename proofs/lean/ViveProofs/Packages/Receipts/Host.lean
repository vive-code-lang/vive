-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Header

/-! Rebuilding a colocated host or a separate wrapper from the
    initial recipe's reads, including its optional inline header. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package
open HostRecipe (root)

variable {l r : Placement} {u : UnitReads} {e : Export} {v : Recipe} {o : RecipeOptions}

structure Host (l r : Placement) (e : Export) (u : UnitReads) : Prop where
  binding : root l e = root r e
  policy : Policy l r (root l e)
  installed : (source l (root l e)).decl.nativeLeaf.isSome → (l.facts.read (root l e)).effects = (r.facts.read (root l e)).effects
  inline : e.headerInline → Header l r e u

private def observation (l : Placement) (n : String) :=
  if !l.boundaries.contains n then packed l n else (l.facts.read n).body

private def provided (l : Placement) (n : String) :=
  if (observation l n).decl.nativeLeaf.isSome then [(n,(l.facts.read n).effects)] else []

private structure Seen (l r : Placement) (n : String) : Prop where
  cut : l.boundaries.contains n = r.boundaries.contains n
  body : observation l n = observation r n
  effects : provided l n = provided r n
  owner : owner l n = owner r n

private theorem seen (inputs : Inputs l r u) (site : Host l r e u) (ctx : Context l r)
    (hit : if l.boundaries.contains (root l e) then root l e ∈ u.boundaries else root l e ∈ u.bodies) :
    Seen l r (root l e) := by
  let n := root l e
  by_cases boundary : l.boundaries.contains (root l e)
  · rw [if_pos boundary] at hit
    have place := inputs.shared _ (.inr hit)
    have ⟨used,summary⟩ := Prod.mk.inj (inputs.contacts _ hit)
    refine ⟨place,?_,?_,(inputs.arguments ctx (.inr hit)).2⟩ <;>
      simp [provided,observation,←place,boundary,used,summary]
  · rw [if_neg boundary] at hit
    have place := inputs.shared _ (.inl hit)
    have copy := inputs.bodies _ hit
    have read : observation l n = packed l n := by simp [n,observation,boundary]
    have same : observation l (root l e) = observation r (root l e) := by simp [observation,←place,boundary,copy]
    refine ⟨place,same,?_,(inputs.arguments ctx (.inl hit)).2⟩
    unfold provided
    rw [←same]
    split
    · rename_i local_
      rw [read] at local_
      rw [site.installed local_]
    · rfl

private theorem Seen.method (h : Seen l r (root l e)) (bound : root l e = root r e) :
    l.hostDefinition e = r.hostDefinition e := by
  have method (l : Placement) : l.hostDefinition e =
      (!e.headerInline && !l.boundaries.contains (root l e) && (observation l (root l e)).decl.nativeLeaf.isNone) := by
    unfold Placement.hostDefinition observation
    simp only [root]
    cases l.boundaries.contains (l.workers.exportRoot e) <;> simp [packed,source,Body.pack,Vive.Compiler.Package.SavedFrame.body]
  rw [method,method,←bound,h.cut,h.body]

private theorem Seen.wrapper (h : Seen l r (root l e)) (ctx : Context l r) (site : Host l r e u)
    (inputs : Inputs l r u) (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (header : r.inlineBodies e = .ok v.inlineBodies) (tables : Tables l r o u) : buildWrapper l o e = buildWrapper r o e := by
  let names := v.inlineBodies.map (·.decl.name)
  have editors : headerResidents l.workers.graph.residentEdits names =
      headerResidents r.workers.graph.residentEdits names := by
    unfold headerResidents
    split
    · rfl
    · apply residents (f := (Std.HashSet.ofList names).contains) inputs.residents
      intro key found
      have mem : key ∈ names := by simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem] using found
      apply keys_read (.inl ?_)
      by_cases ask : e.headerInline
      · simpa only [info.reads,if_pos ask] using mem
      · have empty : v.inlineBodies = [] := by simpa [HostRecipe.Header,ask] using old
        simp [names,empty] at mem
  unfold names at editors
  let n := l.workers.exportRoot e
  have key : r.workers.exportRoot e = n := site.binding.symm
  have owned : l.workers.byName[n]!.decl.args.head?.any (·.ty == .owner) =
      r.workers.byName[n]!.decl.args.head?.any (·.ty == .owner) := h.owner
  have frames : l.framesFor n = r.framesFor n := site.policy.frames
  have flags : l.convention.flags.getD n 0 = r.convention.flags.getD n 0 := site.policy.flags
  have use : l.convention.runtime n = r.convention.runtime n := site.policy.runtime
  have cut : l.boundaries.contains n = r.boundaries.contains n := h.cut
  have body : observation l n = observation r n := h.body
  have effects : provided l n = provided r n := h.effects
  have lookup : (if !l.boundaries.contains n then [] else l.literalReads o [n]) =
      (if !r.boundaries.contains n then [] else r.literalReads o [n]) := by
    rw [←cut]
    by_cases active : l.boundaries.contains n
    · have used : [n] ⊆ u.boundaries := by
        rw [info.boundaries]
        change [n] ⊆ (if l.boundaries.contains n then [n] else []) ++ _
        simp [active]
      simp [active,tables.reads inputs used (member := none) (by simp)]
    · simp [active]
  let included := if e.headerInline then v.inlineBodies else [observation l n]
  have images : l.rowImages included = r.rowImages included := by
    apply inputs.rowImages
    intro b mem
    unfold included at mem
    by_cases requested : e.headerInline
    · rw [if_pos requested] at mem
      left
      apply keys_read (.inl ?_)
      rw [info.reads,if_pos requested]
      exact List.mem_map.mpr ⟨b,mem,rfl⟩
    · rw [if_neg requested] at mem
      have eq := List.mem_singleton.mp mem
      subst b
      by_cases boundary : l.boundaries.contains n
      · right
        refine ⟨n,?_,by simp [observation,boundary]⟩
        rw [info.boundaries]
        change n ∈ (if l.boundaries.contains n then [n] else []) ++ _
        simp [boundary]
      · left
        rw [show observation l n = packed l n by simp [observation,boundary]]
        apply keys_body
        rw [info.reads,if_neg requested]
        change n ∈ (if l.boundaries.contains n then [] else [n])
        simp [boundary]
  unfold included at images
  rw [body] at images
  unfold observation packed source at images
  unfold provided at effects
  unfold observation packed source at effects body
  unfold buildWrapper
  dsimp only
  simp only [key]
  unfold n at *
  simp only [effects]
  simp only [body,lookup]
  simp only [HostRecipe.header_iff.mpr old,header,bind,Except.bind,ctx.includes,owned,use,cut,editors,frames,flags,images]

private theorem host' (ran : buildHost l o e = .ok (v,u)) (ctx : Context l r) (inputs : Inputs l r u)
    (site : Host l r e u) (direct : l.hostDefinition e)
    (op : Optimization l r o (root l e) u) (tables : Tables l r o u) : buildHost r o e = .ok (v,u) := by
  have decl : r.workers.exportRoot e = l.workers.exportRoot e := site.binding.symm
  have runtime : l.convention.runtime (l.workers.exportRoot e) = r.convention.runtime (l.workers.exportRoot e) := site.policy.runtime
  have first := ran
  unfold buildHost hostFrom at first
  simp only [direct,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at first
  obtain ⟨⟨w,uses⟩,body,done⟩ := Result.bind_ok first
  have same : uses = u := congrArg Prod.snd (Except.ok.inj done)
  subst uses
  have mem := root_read body
  have next := worker body ctx inputs site.policy op tables
  have defn : l.workers.byName[l.workers.exportRoot e]!.decl = r.workers.byName[l.workers.exportRoot e]!.decl :=
    declaration (inputs.bodies _ mem)
  have choice := inputs.shared _ (.inl mem)
  have active : r.hostDefinition e = true := by
    unfold Placement.hostDefinition at direct ⊢
    simp only [decl,←defn,←choice]
    exact direct
  rw [←ran]
  unfold buildHost hostFrom
  simp only [active,direct,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind,decl,next,body,runtime,defn]

theorem host (ran : buildHost l o e = .ok (v,u)) (ctx : Context l r) (inputs : Inputs l r u)
    (site : Host l r e u) (optimized : l.hostDefinition e → Optimization l r o (root l e) u)
    (tables : Tables l r o u) :
    buildHost r o e = .ok (v,u) := by
  by_cases direct : l.hostDefinition e
  · exact host' ran ctx inputs site direct (optimized direct) tables
  · have cert := HostRecipe.built ran
    have wrapper := cert.contents
    rw [if_neg direct] at wrapper
    have witness := seen inputs site ctx (leaves wrapper cert.header site.inline)
    have choice := witness.method site.binding
    have body := header wrapper cert.header ctx inputs site.binding site.inline
    have value := witness.wrapper (o := o) ctx site inputs wrapper cert.header body tables
    rw [←ran]
    unfold buildHost hostFrom
    have off : l.hostDefinition e = false := by simpa using direct
    simp only [←choice,off,Bool.not_false,Bool.false_eq_true,↓reduceIte,value]

end ViveProofs.Packages.Receipts
