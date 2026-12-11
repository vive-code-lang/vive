-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans

/-! Runtime selection expressed over the actual procedures and installed
    objects. The planning metadata can be recovered from this graph. -/
namespace ViveProofs.Packages.Runtime
open Vive.Core Vive.Compiler.Package
open Layout (Names Links)

def Dependency (g : Checked) (q : CheckedProc) (n : String) :=
  (q.callSites.isOk ∧ ∃ ts, q.Invokes n ts) ∨
    ∃ edit, (Std.HashMap.ofList g.residentEdits)[q.decl.name]? = some edit ∧ edit.target = n

def Calls (g : Checked) (n k : String) := ∃ q ∈ g.procs, q.decl.name = n ∧ Dependency g q k

def Supplies (closed : Bool) (q : CheckedProc) :=
  (∃ w, q.decl.nativeLeaf = some (.linked w) ∧ w.banks) ∨
  (closed = false ∧ ∃ s ∈ q.decl.args, s.ty = .owner) ∨
  (∃ op yes no, IR.Instruction.step op yes no ∈ q.code.toList ∧ BankEffects.needsBank q.decl.args.length false false op)

private def stores (arity : Nat) : Instr → Bool
  | .step op .. => BankEffects.needsBank arity false false op
  | _ => false

private theorem operation (a : Nat) (xs : List Instr) :
    xs.any (stores a) ↔ ∃ op yes no, IR.Instruction.step op yes no ∈ xs ∧ BankEffects.needsBank a false false op := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨ins,m,active⟩
    cases ins <;> try contradiction
    exact ⟨_,_,_,m,active⟩
  · rintro ⟨op,y,n,m,active⟩
    exact ⟨_,m,active⟩

theorem supplies (closed : Bool) (q : CheckedProc) : saves closed q ↔ Supplies closed q := by
  unfold saves Supplies
  have used : q.code.any (stores q.decl.args.length) ↔ ∃ op y n,
      IR.Instruction.step op y n ∈ q.code.toList ∧ BankEffects.needsBank q.decl.args.length false false op := by
    rw [←Array.any_toList,operation]
  rw [←used]
  cases q.decl.nativeLeaf with
  | none => simp [stores]; rfl
  | some leaf => cases leaf <;> simp [stores,or_assoc] <;> rfl

def Saves (g : Checked) (closed : Bool) (n : String) := ∃ q ∈ g.procs, q.decl.name = n ∧ Supplies closed q

def External (w : Workers) (objects : Links) (n : String) :=
  objects.isEmpty = false ∧ Objects.Reference w.byName (.ofList w.index.definitions) objects n

def Observes (w : Workers) (objects : Links) (closed : Bool) :=
  BankRoots.Component (Saves w.graph closed) (fun n => Environment.Requires w.graph n 0) (External w objects) (Calls w.graph)

theorem dependency (w : Workers) (q : CheckedProc) (n : String) : n ∈ Layout.deps w q ↔ Dependency w.graph q n := by
  have append (rs : Std.HashMap String ResidentCall) (key : String) (direct : List String) :
      withResident rs key direct = direct ++ (rs[key]?).toList.map (·.target) := by
    unfold withResident
    cases rs[key]? <;> simp
  simp [Layout.deps,dependencies,append,Dependency,Environment.calls_iff]

/-- Reading a packed body for linkage and querying the checked graph
    observe the same ordered calls, including callbacks. -/
theorem packed_dependencies (q : CheckedProc) (rs : Std.HashMap String ResidentCall) :
    (Body.pack q).dependencies rs = dependencies rs q := by
  have eq : q.bodyFlow = q.decl.bodyFlow q.code := by
    unfold CheckedProc.bodyFlow Proc.bodyFlow
    split
    · rfl
    · exact q.graph.flow_eq
  simp only [Body.dependencies, Body.pack, Vive.Compiler.Package.SavedFrame.body, dependencies, calls, CheckedProc.callSites, eq]
  cases q.decl.bodyFlow q.code <;> rfl

theorem child (h : Layout.Derived l p es trust summary objects archive closed selection) :
    Contents.Child l o copies root n k ↔ ¬Contents.Cut l o copies root n ∧ Dependency l.workers.graph (Contents.localBody l o root n) k := by
  rw [Contents.Child,h.deps,dependency]

private theorem defined (h : Environment.Requires g n bit) : ∃ q ∈ g.procs, q.decl.name = n := by
  cases h with
  | own origin =>
    obtain ⟨q,hit,_⟩ := origin
    exact ⟨q,List.mem_reverse.mp (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩
  | call via _ =>
    obtain ⟨q,m,eq,_⟩ := via
    exact ⟨q,m,eq⟩

variable {w : Workers} {closed : Bool} {n k : String}

theorem saves_iff : BankRoots.Saves (Layout.describeNodes w closed true headers images) n ↔ Saves w.graph closed n := by
  unfold BankRoots.Saves Saves Layout.describeNodes
  constructor
  · rintro ⟨node,m,save⟩
    obtain ⟨q,hit,eq⟩ := List.mem_map.mp m
    cases eq
    exact ⟨q,hit,rfl,(supplies _ _).mp save⟩
  · rintro ⟨q,hit,rfl,save⟩
    exact ⟨_,List.mem_map.mpr ⟨q,hit,rfl⟩,(supplies _ _).mpr save⟩

/-- Saturating the placement graph preserves absent, unique and shared callees. -/
theorem placement_count (calls : List String) (key : String) :
    (placementCalls calls).count key = min 2 (calls.count key) := by
  have aux (xs : List String) (counts : Std.HashMap String Nat) (edges : List String)
      (same : counts.getD key 0 = edges.count key) (bound : edges.count key ≤ 2) :
      (placementCalls.collect xs counts edges).count key = min 2 (edges.count key + xs.count key) := by
    induction xs generalizing counts edges with
    | nil => simp [placementCalls.collect,Nat.min_eq_right bound]
    | cons x xs ih =>
      by_cases hit : x = key
      · subst x
        simp only [placementCalls.collect,same,List.count_cons_self]
        split
        · rw [ih _ _ (by simp) (by simp; omega),List.count_cons_self]
          omega
        · rw [ih _ _ same bound]
          omega
      · simp only [placementCalls.collect,List.count_cons_of_ne hit]
        split
        · rw [ih _ _ (by simpa [Std.HashMap.getD_insert,hit] using same) (by simpa [hit] using bound),
            List.count_cons_of_ne hit]
        · exact ih counts edges same bound
  simpa [placementCalls] using aux calls {} [] (by simp) (by simp)

theorem placement_calls (calls : List String) (key : String) :
    key ∈ placementCalls calls ↔ key ∈ calls := by
  simp [← List.count_pos_iff,placement_count]
  omega

theorem calls_iff : BankRoots.Calls (Layout.describeNodes w closed only headers images) n k ↔ Calls w.graph n k := by
  constructor
  · rintro ⟨node,m,site⟩
    obtain ⟨q,hit,eq⟩ := List.mem_map.mp m
    cases eq
    exact ⟨q,hit,rfl,(dependency _ _ _).mp ((placement_calls _ _).mp site)⟩
  · rintro ⟨q,hit,rfl,site⟩
    exact ⟨_,List.mem_map.mpr ⟨q,hit,rfl⟩,(placement_calls _ _).mpr ((dependency _ _ _).mpr site)⟩

theorem carries_iff : BankRoots.Carries (Layout.describeNodes w closed only headers images) n ↔ Environment.Requires w.graph n 0 := by
  constructor
  · rintro ⟨node,m,carry⟩
    obtain ⟨q,hit,eq⟩ := List.mem_map.mp m
    cases eq
    exact (Environment.environment_iff _ _ _).mp carry
  · intro requires
    obtain ⟨q,hit,rfl⟩ := defined requires
    exact ⟨_,List.mem_map.mpr ⟨q,hit,rfl⟩,(Environment.environment_iff _ _ _).mpr requires⟩

theorem component : BankRoots.Observed (Layout.describeNodes w closed true headers images) (BankRoots.sources w objects) n ↔
    Observes w objects closed n :=
  BankRoots.Component.congr (fun _ => saves_iff) (fun _ => carries_iff)
    (fun _ => Objects.nativeReferences_exact) (fun _ _ => calls_iff)

variable {l : Placement} {out : LinkPlan} {exports : List Export} {archive : Names} {objects : Links}
  (h : Plans.Certificate p exports trusted ⟨o,objects,archive,closed,none⟩ out l ws hs)
include h

theorem banks : n ∈ out.bankRoots ↔ hostOnly closed exports archive ∧ Observes l.workers objects closed n := by
  rw [h.banks,BankRoots.Required,LinkConfig.hostOnly,h.units.nodes,h.layout.nodes]
  cases hostOnly closed exports archive <;> simp [component]

def Required (w : Workers) (objects : Links) (closed standalone : Bool) (n : String) :=
  ((standalone = false ∨ Observes w objects closed n) ∧ Environment.Requires w.graph n 0) ∨ Environment.Requires w.graph n 3

theorem requires : Plans.Runtime l.workers.graph (hostOnly closed exports archive) out.bankRoots n ↔
    Required l.workers objects closed (hostOnly closed exports archive) n := by
  unfold Plans.Runtime Required
  rw [banks h]
  cases hostOnly closed exports archive <;> simp

theorem worker (m : r ∈ out.units) (notHost : r.host = false) :
    r.runtime ↔ Required l.workers objects closed (hostOnly closed exports archive) r.symbol :=
  (h.native m notHost).2.2.1.trans (requires h)

theorem host (m : r ∈ out.units) (exported : r.host) :
    ∃ e ∈ exports, e.host ∧ r.symbol = e.symbol ∧
      (r.runtime ↔ Required l.workers objects closed (hostOnly closed exports archive) (HostRecipe.root l e) ∨
        HostRecipe.owner l e) := by
  obtain ⟨e,entry,used,_,_,unit⟩ := h.external m exported
  exact ⟨e,entry.1,entry.2.1,unit.symbol,by rw [used,requires h]⟩

end ViveProofs.Packages.Runtime
