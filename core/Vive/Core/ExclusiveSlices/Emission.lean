-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.GroupOrigin

/-! A successful pass either keeps the program or publishes built-in
    operations, resident editors and one ordered group per source.
    All clients share the same lexical scopes and target table. -/
namespace Vive.Core.ExclusiveSlices
open Result

/-- A signature constructed with fresh slots and ordinary bindings. -/
structure FreshSignature (d : Proc) : Prop where
  values : d.valueInputs = []
  staged : d.stagedResults = []
  args : d.args.all (·.placeHome.isNone)
  locals : d.locals.all (·.placeHome.isNone)
  mapped : d.byteMap = none
  leaf : d.nativeLeaf = none
  private_ : d.isPrivate = true
  method : d.isMethod = false
  callback : d.callback = none
  mode : d.foreignMode = .localCall

/-- Built-in workers have one source site, no leading child parameters
    and only commands with operands. -/
structure Builtin (d : Proc) : Prop extends FreshSignature d where
  plain : (children d).isEmpty
  site : d.location = "<mutslice.exchange>" ∨ d.location = "<mutslice.swap>" ∨ d.location = "<buffer.repeat>"
  operands : d.body.toList.all fun row => match row.words with | _ :: _ :: _ => true | _ => false
  locations : d.body.toList.map Line.location = List.replicate d.body.size d.location

inductive Operation (editors : List (Proc × Option ResidentCall)) : Proc → Prop where
  | kernel (ok : Builtin d) : Operation editors d
  | editor (mem : (d,r) ∈ editors) : Operation editors d

private theorem prepend {qs : List Proc} (active : Bool) (ok : Builtin d) (rest : ∀ q ∈ qs, Operation editors q) :
    ∀ q ∈ (if active then d :: qs else qs), Operation editors q := by
  split
  · exact List.forall_mem_cons.mpr ⟨.kernel ok,rest⟩
  · exact rest

def scopedWorkers (ds : List Proc) (groups : List Group) :=
  (ds.zip groups).flatMap fun (src,g) => if (children src).isEmpty then [] else g.members

private theorem regular (d : Proc) (no : ∀ s ∈ d.args, ¬(element? s.ty).isSome) : (children d).isEmpty := by
  unfold children
  cases xs : d.args with
  | nil => rfl
  | cons s rest => simp [no s (by simp [xs])]

inductive Emission (p : Program) (headers : List Proc) (external : List SliceInterface) :
    Program → List Proc → Option Authored → List (Proc × ResidentCall) → Prop where
  | unchanged (plain : ∀ d ∈ p.procs, (children d).isEmpty) :
      Emission p headers external p [] none []
  | expanded (locals : ProcedureScope) (groups : List Group)
      (bind_ : ProcedureScope.bind p.procs = .ok locals)
      (imports : locals.addImports (headers ++ external.map (·.source)) = .ok scope)
      (edits : editTargets p.records scope n stem p.procs = .ok (keys,editors))
      (made : p.procs.mapM (lowerProc p.records scope ids keys n pairs bound) = .ok groups)
      (ops : ∀ d ∈ added, Operation editors d) :
      Emission p headers external {p with procs := added ++ groups.flatMap Group.members}
        (added ++ scopedWorkers p.procs groups)
        (some ⟨scope,Group.targets locals.procs groups,aliases,replay,remembered⟩)
        (editors.filterMap fun (worker,edit) => edit.map (worker,·))

theorem emission (run : lower p hs ext ns retain templates = .ok (q,workers,a,rs)) :
    Emission p hs ext q workers a rs := by
  simp only [lower,pure_bind] at run
  split at run
  · obtain ⟨_,bind_,run⟩ := bind_ok run
    obtain ⟨_,imports,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨⟨_,_⟩,edits,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,made,run⟩ := bind_ok run
    cases run
    refine .expanded _ _ bind_ imports edits made (prepend _ ?_ (prepend _ ?_ (prepend _ ?_ ?_)))
    · exact ⟨by constructor <;> rfl,rfl,.inr (.inr rfl),rfl,rfl⟩
    · exact ⟨by constructor <;> rfl,rfl,.inl rfl,rfl,rfl⟩
    · exact ⟨by constructor <;> rfl,rfl,.inr (.inl rfl),rfl,rfl⟩
    · intro d mem
      obtain ⟨⟨v,r⟩,hit,rfl⟩ := List.mem_map.mp mem
      exact .editor hit
  · rename_i plain
    cases run
    simp only [List.any_eq_true,needsWorker,Bool.or_eq_true,not_or,not_exists,not_and] at plain
    exact .unchanged (fun d m => regular d (plain d m).1)

theorem ordinary_group (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : (children d).isEmpty) :
    ∃ rows, Rewritten records scope ids edits n d [] rows ∧ group = ⟨{d with body := rows},[]⟩ := by
  cases group_origin run with
  | ordinary _ read => exact ⟨_,read,rfl⟩
  | child _ layout _ _ =>
    have h := layout.count
    simp [List.isEmpty_iff.mp plain] at h

/-- A source member retains a primary worker in the output program. -/
theorem Emission.primary {P : Proc → Prop} (h : Emission p hs ext q ws a rs) (mem : d ∈ p.procs)
    (plain : (children d).isEmpty → P d)
    (made : ∀ {scope ids edits n pairs bound g}, lowerProc p.records scope ids edits n pairs bound d = .ok g → P g.worker) :
    ∃ w ∈ q.procs, P w := by
  cases h with
  | unchanged no => exact ⟨d,mem,plain (no d mem)⟩
  | expanded _ _ _ _ _ map _ =>
    obtain ⟨g,hit,done⟩ := mapM_keeps map mem
    exact ⟨g.worker,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hit,List.mem_cons_self⟩),made done⟩

/-- Every worker exposed for linking belongs to the emitted program. -/
theorem Emission.workers (h : Emission p hs ext q ws a rs) : ws ⊆ q.procs := by
  cases h with
  | unchanged => simp
  | expanded =>
    intro w hit
    rcases List.mem_append.mp hit with operation|child
    · exact List.mem_append_left _ operation
    obtain ⟨⟨d,g⟩,pair,mem⟩ := List.mem_flatMap.mp child
    dsimp only at mem
    split at mem <;> try contradiction
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,(List.of_mem_zip pair).2,mem⟩)

end Vive.Core.ExclusiveSlices
