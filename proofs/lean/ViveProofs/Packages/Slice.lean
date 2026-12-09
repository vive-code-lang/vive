-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Slice.Order
import ViveProofs.Packages.Replay

/-! VC-017/019. Slice an accepted native link using the complete
    source roots, emitted object boundaries and bank convention. -/
namespace ViveProofs.Packages.Slice
open Vive.Core Vive.Compiler.Package

variable {separate : Std.HashSet String}

def selection (exports : List Export) (out : LinkPlan) (names : List String) : Selection :=
  ⟨exports.map (·.name),out.facts.map Prod.fst,names,out.singleUses,out.bankRoots⟩

def request (r : LinkRequest) (out : LinkPlan) (names : List String) :=
  {r with selection := some (selection r.exports out names)}

def symbols (out : LinkPlan) := out.units.map Recipe.symbol

variable {p : Checked} {es : List Export} {trusted : List String}
  {summaries : Layout.Summaries} {optimize : Bool} {objects : Layout.Links} {archive : Layout.Names}
  {dirs : Option (List (String × String))} {closed : Bool} {out : LinkPlan} {r : LinkRequest}

/-- Any selection of native symbols, including an empty selection,
    returns exactly the corresponding recipes, use receipts and boundary
    facts in their original order. The global placement data agree. -/
theorem plan_selected (full : plan p es trusted summaries optimize objects archive dirs closed none separate = .ok out)
    (names : List String) :
    plan p es trusted summaries optimize objects archive dirs closed (some (selection es out names)) separate = .ok (select names out) := by
  obtain ⟨l,run,hit⟩ := Result.bind_ok full
  obtain ⟨_,_,prod⟩ := Products.linked hit
  have order : out.facts.map Prod.fst = l.entries := by simp [prod.boundaries,List.map_map,Function.comp_def]
  have slice := prepare run (s := selection es out names) rfl prod.banks prod.single order
  unfold plan
  dsimp only
  rw [slice]
  exact linked hit (Layout.derived run).mask

theorem compile (initial : r.compile units = .ok out) (full : r.selection = none) (names : List String) :
    (request r out names).compile units = .ok (select names out) := by
  obtain ⟨p,linked,ok⟩ := Result.bind_ok initial
  unfold LinkRequest.planLinked at ok
  rw [full] at ok
  unfold LinkRequest.compile
  rw [linked]
  exact plan_selected ok names

/-- The complete declaration receipt is necessary and sufficient even
    when emitting one recipe from a placement with all the roots. -/
theorem minimum (full : plan p es trusted summaries optimize objects archive dirs closed none separate = .ok out)
    (names keys : List String) :
    plan (Replay.retain p keys) es trusted summaries optimize objects archive dirs closed (some (selection es out names)) separate = .ok value ↔
      out.reads ⊆ keys ∧ value = select names out := Replay.retain_iff (plan_selected full names)

theorem recipe {r : Recipe} : r ∈ (select keys out).units ↔ r ∈ out.units ∧ r.symbol ∈ keys := by
  simp [select,keep]

theorem receipt : (n,u) ∈ (select keys out).uses ↔ (n,u) ∈ out.uses ∧ n ∈ keys := by
  simp [select,keep]

theorem fact : (n,b) ∈ (select keys out).facts ↔ (n,b) ∈ out.facts ∧ n ∈ keys := by
  simp [select,keep]

theorem selected_all (prod : Products.Assembled l es o out ws hs) (all : symbols out ⊆ keys) :
    select keys out = out := by
  have units : out.units.filter (keep keys ·.symbol) = out.units := by
    apply List.filter_eq_self.mpr
    intro r hit
    simpa [keep] using all (List.mem_map.mpr ⟨r,hit,rfl⟩)
  have uses : out.uses.filter (keep keys ·.1) = out.uses := by
    apply List.filter_eq_self.mpr
    intro r hit
    have valid : r.1 ∈ symbols out := by rw [symbols,prod.names]; exact List.mem_map.mpr ⟨r,hit,rfl⟩
    simpa [keep] using all valid
  have facts : out.facts.filter (keep keys ·.1) = out.facts := by
    apply List.filter_eq_self.mpr
    intro r hit
    rw [prod.boundaries] at hit
    obtain ⟨n,req,rfl⟩ := List.mem_map.mp hit
    obtain ⟨v,u,_,found,cert⟩ := prod.worker req
    simpa [keep] using all (List.mem_map.mpr ⟨v,found.1,cert.symbol⟩)
  simp only [select,units,uses,facts]

theorem entire (initial : r.compile units = .ok out) (full : r.selection = none) (all : symbols out ⊆ keys) :
    (request r out keys).compile units = .ok out := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok initial
  obtain ⟨_,_,_,cert⟩ := Plans.planned ok
  rw [compile initial full,selected_all cert.units all]

def objectNames (out : LinkPlan) := (out.units.filter (!·.host)).map Recipe.symbol

private theorem objectNames_iff : n ∈ objectNames out ↔ Plans.Worker out n := by
  simp [objectNames,Plans.Worker,and_assoc]

def restored (es : List Export) (out : LinkPlan) (names order : List String) :=
  {selection es out names with boundaries := order}

theorem plan_restored (full : plan p es trusted summaries optimize objects archive dirs closed none separate = .ok out)
    (same : Equivalent order (objectNames out)) (names : List String) :
    ∃ used, plan p es trusted summaries optimize objects archive dirs closed (some (restored es out names order)) separate = .ok used ∧
      Agreement (select names out) used := by
  obtain ⟨l,prepare,hit⟩ := Result.bind_ok full
  obtain ⟨ws,hs,built⟩ := Products.linked hit
  let s := restored es out names order
  have filtered := linked (names := names) hit (Layout.derived prepare).mask
  have cert : Plans.Certificate p es trusted ⟨summaries,optimize,dirs,separate⟩ objects archive closed none out l ws hs := ⟨prepare,built⟩
  have keys : Equivalent s.boundaries l.entries := fun n => (same n).trans (objectNames_iff.trans cert.worker_request)
  have relist := place prepare (s := s) rfl built.banks built.single
  obtain ⟨next,run,agree⟩ := (reorder cert.layout keys).assemble filtered
  refine ⟨next,?_,agree⟩
  unfold plan
  dsimp only
  rw [relist]
  exact run

def resume (r : LinkRequest) (out : LinkPlan) (names order : List String) :=
  {r with selection := some (restored r.exports out names order)}

/-- A persisted plan can reconstruct boundaries from its non-host
    recipes, including a dictionary that reorders or coalesces keys.
    With the complete root list, each selected recipe and its receipt
    is identical and all global decisions are reproduced. -/
theorem compile_restored (initial : r.compile units = .ok out) (full : r.selection = none)
    (same : Equivalent order (objectNames out)) (names : List String) :
    ∃ used, (resume r out names order).compile units = .ok used ∧ Agreement (select names out) used := by
  obtain ⟨p,linked,ok⟩ := Result.bind_ok initial
  unfold LinkRequest.planLinked at ok
  rw [full] at ok
  obtain ⟨next,run,id⟩ := plan_restored ok same names
  refine ⟨next,?_,id⟩
  unfold LinkRequest.compile
  rw [linked]
  exact run

theorem under_edits (initial : r.compile units = .ok out) (full : r.selection = none)
    (left : coalesce units = .ok u) (right : coalesce after = .ok v) (unchanged : Replay.Archives.Agreement u v out.reads)
    (effects : Replay.EffectsAgree (r.options units).summaries (r.options after).summaries)
    (same : Equivalent order (objectNames out)) (names : List String) :
    ∃ used, (resume r out names order).compile after = .ok used ∧ Agreement (select names out) used :=
  compile_restored (Replay.images initial left right unchanged effects) full same names

end ViveProofs.Packages.Slice
