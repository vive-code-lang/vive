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

private def moveWorker (packageName : String) (d : Proc) :=
  if d.origin == "<mutslice>" then {d with origin := packageName ++ "/<mutslice>"} else d

/-- Intrinsic workers belong to the publishing package's own
    namespace. Resident editors retain their source position. -/
def placed (packageName : String) (d : Proc) := if packageName.isEmpty then d else moveWorker packageName d

private theorem placements (ns : String) (xs : List Proc) :
    (if ns.isEmpty then xs else xs.map fun d =>
      if d.origin == "<mutslice>" then {d with origin := ns ++ "/<mutslice>"} else d) = xs.map (placed ns) := by
  by_cases h : ns.isEmpty
  · have eq : placed ns = id := by funext d; simp [placed,h]
    simp [eq,h]
  have eq : placed ns = moveWorker ns := by funext d; simp [placed,h]
  rw [eq,if_neg h]
  rfl

theorem placed_shape (ns : String) (d : Proc) : placed ns d = {d with origin := (placed ns d).origin} := by
  unfold placed moveWorker
  split <;> first | rfl | split <;> rfl

/-- Built-in workers have one source site, no leading child parameters
    and only commands with operands. -/
structure Builtin (d : Proc) : Prop extends FreshSignature d where
  plain : (children d).isEmpty
  site : d.location = "<mutslice.exchange>" ∨ d.location = "<mutslice.swap>" ∨ d.location = "<buffer.repeat>"
  operands : d.body.toList.all fun row => match row.words with | _ :: _ :: _ => true | _ => false
  locations : d.body.toList.map Line.location = List.replicate d.body.size d.location

inductive Operation (ns : String) (editors : List (Proc × Option ResidentCall)) : Proc → Prop where
  | kernel (ok : Builtin d) : Operation ns editors d
  | editor (mem : (d,r) ∈ editors) : Operation ns editors (placed ns d)

private theorem Builtin.publish (h : Builtin d) : Builtin (placed ns d) := by
  rw [placed_shape]
  obtain ⟨fresh,plain,site,args,loc⟩ := h
  exact ⟨by cases fresh; constructor <;> assumption,plain,site,args,loc⟩

private theorem operations (ns : String) (editors : List (Proc × Option ResidentCall)) (withSwap withRepeat : Bool)
    (x y z : Proc) (exchange : Builtin x) (swap : Builtin y) (fill : Builtin z) :
    let raw := x :: ((if withSwap then [y] else []) ++ editors.map Prod.fst)
    let ops := if ns.isEmpty then raw else raw.map fun d =>
      if d.origin == "<mutslice>" then {d with origin := ns ++ "/<mutslice>"} else d
    ∀ d ∈ (if withRepeat then z :: ops else ops), Operation ns editors d := by
  have edited : ∀ d ∈ editors.map Prod.fst, Operation ns editors (placed ns d) := by
    intro d mem
    obtain ⟨⟨v,r⟩,in_,rfl⟩ := List.mem_map.mp mem
    exact .editor in_
  dsimp only
  rw [placements]
  have left : Operation ns editors (placed ns x) := .kernel exchange.publish
  have right : Operation ns editors (placed ns y) := .kernel swap.publish
  have repeat_ : Operation ns editors z := .kernel fill
  cases withSwap <;> cases withRepeat <;>
    simp only [Bool.false_eq_true,if_true,if_false,List.forall_mem_cons,List.forall_mem_map,List.forall_mem_append]
  all_goals simp_all; exact edited

def scopedWorkers (ds : List Proc) (groups : List Group) :=
  (ds.zip groups).flatMap fun (src,g) => if (children src).isEmpty then [] else g.members

private theorem regular (d : Proc) (no : ∀ s ∈ d.args, ¬(element? s.ty).isSome) : (children d).isEmpty := by
  unfold children
  cases xs : d.args with
  | nil => rfl
  | cons s rest => simp [no s (by simp [xs])]

inductive Emission (p : Program) (headers : List Proc) (external : List SliceInterface) (ns : String) :
    Program → List Proc → Option Authored → List (Proc × ResidentCall) → Prop where
  | unchanged (plain : ∀ d ∈ p.procs, (children d).isEmpty) :
      Emission p headers external ns p [] none []
  | expanded (locals : ProcedureScope) (groups : List Group)
      (bind_ : ProcedureScope.bind p.procs = .ok locals)
      (imports : locals.addImports (headers ++ external.map (·.source)) = .ok scope)
      (edits : editTargets p.records scope n stem p.procs = .ok (keys,editors))
      (made : p.procs.mapM (lowerProc p.records scope ids keys n pairs bound) = .ok groups)
      (ops : ∀ d ∈ added, Operation ns editors d) :
      Emission p headers external ns {p with procs := added ++ groups.flatMap Group.members}
        (added ++ scopedWorkers p.procs groups)
        (some ⟨scope,Group.targets locals.procs groups,aliases,replay,remembered⟩)
        (editors.filterMap fun (worker,edit) => edit.map (worker,·))

theorem emission (run : lower p hs ext ns retain templates = .ok (q,workers,a,rs)) :
    Emission p hs ext ns q workers a rs := by
  simp only [lower,pure_bind] at run
  split at run
  · obtain ⟨_,bind_,run⟩ := bind_ok run
    obtain ⟨_,imports,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨⟨_,_⟩,edits,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,made,run⟩ := bind_ok run
    cases run
    refine .expanded _ _ bind_ imports edits made (operations _ _ _ _ _ _ _ ?_ ?_ ?_)
    · exact ⟨by constructor <;> rfl,rfl,.inl rfl,rfl,rfl⟩
    · exact ⟨by constructor <;> rfl,rfl,.inr (.inl rfl),rfl,rfl⟩
    · exact ⟨by constructor <;> rfl,rfl,.inr (.inr rfl),rfl,rfl⟩
  · rename_i plain
    cases run
    simp only [Bool.or_eq_true,List.any_eq_true,not_or,not_exists,not_and] at plain
    exact .unchanged (fun d m => regular d (plain.1 d m))

theorem ordinary_group (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : (children d).isEmpty) :
    ∃ rows, Rewritten records scope ids edits n d [] rows ∧ group = ⟨{d with body := rows},[]⟩ := by
  cases group_origin run with
  | ordinary _ read => exact ⟨_,read,rfl⟩
  | child _ layout _ _ =>
    have h := layout.count
    simp [List.isEmpty_iff.mp plain] at h

/-- A source member retains a primary worker in the output program. -/
theorem Emission.primary {P : Proc → Prop} (h : Emission p hs ext ns q ws a rs) (mem : d ∈ p.procs)
    (plain : (children d).isEmpty → P d)
    (made : ∀ {scope ids edits n pairs bound g}, lowerProc p.records scope ids edits n pairs bound d = .ok g → P g.worker) :
    ∃ w ∈ q.procs, P w := by
  cases h with
  | unchanged no => exact ⟨d,mem,plain (no d mem)⟩
  | expanded _ _ _ _ _ map _ =>
    obtain ⟨g,hit,done⟩ := mapM_keeps map mem
    exact ⟨g.worker,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hit,List.mem_cons_self⟩),made done⟩

/-- Every worker exposed for linking belongs to the emitted program. -/
theorem Emission.workers (h : Emission p hs ext ns q ws a rs) : ws ⊆ q.procs := by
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
