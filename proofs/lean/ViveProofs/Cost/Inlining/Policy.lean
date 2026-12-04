-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Normalized

/-! Derive an allowance for recursive emission from the compiler’s two call-tree budgets and per-frame equations. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Export (Rates)
open Surface.CallPlan (expansions frameSlots instructions)

/-- The price of a subtree covers label expansion, copying and clearing
    each callee slot, and the fixed continuation code for each frame. -/
def scaled (cost : Rates) (counts : String → Nat) : Rates := fun n =>
  ⟨(cost n).slots,2*(cost n).lines + 3*(cost n).slots + 6*counts n⟩

theorem scaled_width (ctx : Context) (cost : Rates) (counts : String → Nat) (xs : List String) :
    weight (fun y => (fee ctx (scaled cost counts) y).slots) xs ≤ weight (fun y => (cost y).slots) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Worklist.weight_cons,Worklist.weight_cons]
    apply Nat.add_le_add _ ih
    unfold fee; split <;> simp [scaled]

theorem scaled_rows (ctx : Context) (cost : Rates) (counts : String → Nat) (xs : List String) :
    weight (fun y => (fee ctx (scaled cost counts) y).lines) xs ≤
      2*weight (fun y => (cost y).lines) xs + 3*weight (fun y => (cost y).slots) xs + 6*weight counts xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le_ : (fee ctx (scaled cost counts) x).lines ≤ 2*(cost x).lines + 3*(cost x).slots + 6*counts x := by
      unfold fee; split <;> simp [scaled]
    simp only [Worklist.weight_cons]
    omega

theorem charges_frame (h : Export.Equations ds root names rate) (member : name ∈ names) (row : ds[name]? = some d) :
    let charged := Export.calls d.body.toList
    (rate name).slots = slots d (name == root) + weight (fun x => (rate x).slots) charged ∧
    (rate name).lines = d.body.size + weight (fun x => (rate x).lines) charged := by
  rw [h.assigns _ member,Export.frame,read_decl row]
  exact ⟨rfl,rfl⟩

structure Receipts (i : Input) (g : Graph) (rate : Rates) : Prop where
  fits : ∀ x ∈ g.physical.order.toList, Export.Fits (rate x)
  absent : ∀ x, x ∉ g.physical.order.toList → rate x = {}
  before : ∀ x ∈ g.physical.order.toList, ∃ price, rate x = Export.frame g.decls i.entry price x ∧
    ∀ y ∈ CallPlan.children (Export.physicalCalls i) x, rate y = price y

theorem receipts (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (chosen : (choose g i.entry mode).selected = .inline) :
    Export.Small (Export.physicalCalls i) i.entry ∧ ∃ rate, Receipts i g rate := by
  have budget : choose g i.entry mode = .withinBudget := by
    cases e : choose g i.entry mode <;> simp [e,Reason.selected] at chosen ⊢
  obtain ⟨_,nocycle,h,rate,a⟩ := (Export.selection p _ _).mp budget
  have clear_ : (Surface.CallPlan.analyze (Export.physicalCalls i) i.entry).recursive = false :=
    Bool.eq_false_iff.mpr (fun yes => nocycle (.inl (CallPlan.recursive_cycle yes)))
  have order := CallPlan.postorder clear_
  have nodup := (CallPlan.inventory (Export.physicalCalls i) i.entry).1.1
  rw [←p.physical] at order nodup
  rw [p.name idx] at a
  exact ⟨h.2,rate,fun _=>a.fits,fun _=>a.absent,a.prices order nodup⟩

def Matches (ctx : Context) (cost price : Rates) (xs : List String) :=
  ∀ x ∈ xs, ctx.selected.contains x → cost x = price x ∨ cost x = {}

/-- The rate for a child need only agree with the earlier table
    on selected edges that actually name a local frame. -/
theorem measured (count : String → Nat) (h : Matches ctx cost price xs) :
    weight (fun y => (fee ctx (scaled cost count) y).slots) xs ≤ weight (fun y => (price y).slots) xs ∧
    weight (fun y => (fee ctx (scaled cost count) y).lines) xs ≤
      2*weight (fun y => (price y).lines) xs + 3*weight (fun y => (price y).slots) xs + 6*weight (descendants ctx count) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨a,b⟩ := ih (List.forall_mem_cons.mp h).2
    simp only [Worklist.weight_cons]
    by_cases needed : ctx.selected.contains x
    · have ⟨s,l⟩ : (cost x).slots ≤ (price x).slots ∧ (cost x).lines ≤ (price x).lines := by
        rcases h x List.mem_cons_self needed with e | e <;> simp [e]
      have eq : fee ctx (scaled cost count) x = ⟨(cost x).slots,2*(cost x).lines+3*(cost x).slots+6*count x⟩ := by
        simp [fee,needed,scaled]
      have cnt : descendants ctx count x = count x := if_pos needed
      rw [eq,cnt]
      dsimp only
      omega
    have eq : fee ctx (scaled cost count) x = {} := if_neg needed
    rw [eq]
    dsimp only
    omega

theorem Receipts.matches (h : Receipts i g cost) (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (declared : ctx.declarations = g.decls) (normal : Canonical ctx) (member : n ∈ g.physical.order.toList)
    (found : ctx.declarations[n]? = some d) :
    ∃ price, cost n = Export.price d (n == i.entry) price ∧ Matches ctx cost price (Export.calls d.body.toList) := by
  obtain ⟨prior,eq,ready⟩ := h.before n member
  rw [Export.frame,←declared,read_decl found] at eq
  refine ⟨prior,eq,?_⟩
  intro y ref_ use_
  by_cases mem : y ∈ g.physical.order.toList
  · have hit := p.reached idx mem
    rw [←p.decls,←declared] at hit
    exact .inl (ready y (child_link p idx declared normal member found ref_ (Std.HashSet.mem_iff_contains.mpr use_) hit))
  exact .inr (h.absent y mem)

theorem Receipts.allows (h : Receipts i g cost) (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (small : Export.Small (Export.physicalCalls i) i.entry) (match_ : ctx.declarations = g.decls) (normal : Canonical ctx) :
    Allowance ctx i.entry g.physical.order.toList (scaled cost (frames (Export.physicalCalls i) i.entry)) := by
  let count := frames (Export.physicalCalls i) i.entry
  constructor
  · intro n d y child mem found calls use_
    have hit : y ∈ ctx.declarations := by
      simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,use_.2]
    exact child_mem p mem (child_link p idx match_ normal mem found calls use_.1 hit)
  · intro n d mem found
    obtain ⟨price,eq,k⟩ := h.matches p idx match_ normal mem found
    change _ ≤ (cost n).slots
    rw [eq]
    exact Nat.add_le_add_left (measured count k).1 _
  intro n d mem found
  obtain ⟨price,eq,k⟩ := h.matches p idx match_ normal mem found
  have cnt := billed p idx match_ normal small mem (match_ ▸ found)
  have pay := (measured count k).2
  have a : (cost n).slots = slots d (n == i.entry) + weight (fun y => (price y).slots) (Export.calls d.body.toList) := by rw [eq]; rfl
  have b : (cost n).lines = d.body.size + weight (fun y => (price y).lines) (Export.calls d.body.toList) := by rw [eq]; rfl
  change _ ≤ 2*(cost n).lines + 3*(cost n).slots + 6*count n
  dsimp only [count] at cnt pay ⊢
  omega

theorem allows (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (normal : Export.Bare i.frameIndex)
    (small : Export.Small (Export.physicalCalls i) i.entry)
    (equations : Export.Equations g.decls i.entry g.physical.order.toList rate)
    (declared : ctx.declarations = g.decls) :
    Allowance ctx i.entry g.physical.order.toList (scaled rate (frames (Export.physicalCalls i) i.entry)) := by
  have kept : Receipts i g rate := ⟨equations.fits,equations.zero,fun n mem=>⟨rate,equations.assigns n mem,by simp⟩⟩
  exact kept.allows p idx small declared (fun n _ key=>normal n (by rw [←p.decls,←declared]; exact key))

abbrev rowLimit := 2*instructions + 3*frameSlots + 6*expansions

structure Uniform (i : Input) (g : Graph) (rate : Rates) : Prop where
  allowed : ∀ ctx : Context, ctx.declarations = g.decls → Allowance ctx i.entry g.physical.order.toList rate
  within : ∀ x ∈ g.physical.order.toList, (rate x).slots ≤ frameSlots ∧ (rate x).lines ≤ rowLimit

def Within (g : Graph) (rate : Rates) :=
  ∀ x ∈ g.physical.order.toList, (rate x).slots ≤ frameSlots ∧ (rate x).lines ≤ rowLimit

structure Bill (ctx : Context) (i : Input) (g : Graph) (rate : Rates) : Prop where
  allowed : Allowance ctx i.entry g.physical.order.toList rate
  within : Within g rate

theorem price_list (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (chosen : (choose g i.entry mode).selected = .inline) :
    ∃ rate, Within g rate ∧ ∀ ctx, ctx.declarations = g.decls → Canonical ctx → Allowance ctx i.entry g.physical.order.toList rate := by
  obtain ⟨small,rate,table⟩ := receipts p idx chosen
  let count := frames (Export.physicalCalls i) i.entry
  refine ⟨scaled rate count,fun x hx=>?_,fun _=>table.allows p idx small⟩
  have fit := table.fits x hx
  have reach : CallPlan.Reaches (Export.physicalCalls i) i.entry x := by
    rw [←CallPlan.reachable,←p.physical]
    exact hx
  have bound := (fits_tree small reach).2
  unfold Export.Fits at fit
  simp only [scaled,rowLimit]
  dsimp only [count]
  omega

theorem selected (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (normal : Export.Bare i.frameIndex)
    (chosen : (choose g i.entry mode).selected = .inline) : ∃ rate, Uniform i g rate := by
  obtain ⟨rate,fit,allow⟩ := price_list p idx chosen
  exact ⟨rate,fun ctx eq=>allow ctx eq (fun n _ has=>normal n (by rw [←p.decls,←eq]; exact has)),fit⟩

end ViveProofs.Cost.Inlining
