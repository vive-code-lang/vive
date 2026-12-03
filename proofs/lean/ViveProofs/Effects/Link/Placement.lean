-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Symbols

namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)
open Symbols (rename forwarding)

private theorem accumulates {α β : Type} {claim : α → β → Prop} {grow : β → β → Prop}
    {step : β → α → Except String β} {xs : Array α} {start out : β} (ok : xs.foldlM step start = .ok out)
    (refl : ∀ x, grow x x) (trans : ∀ {x y z}, grow x y → grow y z → grow x z)
    (carry : ∀ {x a b}, claim x a → grow a b → claim x b)
    (one : ∀ x a b, step a x = .ok b → grow a b ∧ claim x b) :
    grow start out ∧ ∀ x ∈ xs, claim x out := by
  rw [←Array.foldlM_toList] at ok
  simp only [←Array.mem_toList]
  generalize xs.toList = rows at *
  induction rows generalizing start with
  | nil => cases ok; exact ⟨refl _,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,run,rest⟩ := bind_ok ok
    obtain ⟨add,mem⟩ := one _ _ _ run
    obtain ⟨sub,all⟩ := ih rest
    exact ⟨trans add sub,List.forall_mem_cons.mpr ⟨carry mem sub,all⟩⟩

abbrev Units := Array (String × ParsedModule)

def Placed (u : UnitSource) (d : Decl) (xs : Units) :=
  ∃ m, (u.label,m) ∈ xs ∧ m.name = u.parsed.name ∧ d ∈ m.declarations

def Requested (g : ModuleGraph) (d : Decl) (s : Collected) :=
  ∀ f, d.value = .function f → forwarding f → (Names.collect g).qualifiedTypes ∧ d.name.text ∈ s.forwards

private def Includes (xs ys : Array α) := ∀ x ∈ xs, x ∈ ys

private theorem Includes.refl (a : Array α) : Includes a a := fun _ => id
private theorem Includes.trans (h : Includes a b) (j : Includes b c) : Includes a c := fun x h' => j x (h x h')
private theorem Includes.push (a : Array α) : Includes a (a.push x) := fun _ h => by simp [h]

private theorem Requested.more (r : Requested g d s) (h : Includes s.forwards t.forwards) : Requested g d t :=
  fun _ a b => ⟨(r _ a b).1,h _ (r _ a b).2⟩

private abbrev Local := Collected × Array Decl

private def Grows (p q : Local) :=
  p.1.linked.units = q.1.linked.units ∧ Includes p.1.forwards q.1.forwards ∧ Includes p.2 q.2

private theorem Grows.refl (p) : Grows p p := ⟨rfl,.refl _,.refl _⟩
private theorem Grows.trans (h : Grows a b) (j : Grows b c) : Grows a c :=
  ⟨h.1.trans j.1,h.2.1.trans j.2.1,h.2.2.trans j.2.2⟩

private def Added (g : ModuleGraph) (u : UnitSource) (d : Decl) (s : Local) :=
  ∃ r, rename g u d = .ok r ∧ r ∈ s.2 ∧ Requested g r s.1

private theorem Added.more (add : Added g u d a) (h : Grows a b) : Added g u d b := by
  obtain ⟨r,hit,mem,req⟩ := add
  exact ⟨r,hit,h.2.2 _ mem,req.more h.2.1⟩

theorem collectNames_preserves (names : Array Token) (s) :
    let out := names.foldl (collectName ns owner u d r) s
    out.linked.units = s.linked.units ∧ out.forwards = s.forwards := by
  dsimp only
  rw [←Array.foldl_toList]
  generalize names.toList = xs
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih => exact ih _

private def alias (r : Decl) := r.value matches .function {body := .forwarding .., ..}

private theorem asked (shape : r.value = .function f) : alias r = forwarding f := by
  unfold alias forwarding
  rw [shape]
  obtain ⟨_,_,_,_,_,body,_⟩ := f
  cases body <;> rfl

private theorem added {g : ModuleGraph} {u : UnitSource} (d : Decl) (a b : Local)
    (run : collectDeclaration (Names.collect g) ((Names.collect g).modules.get! u.parsed.name.text) u a d = .ok b) :
    Grows a b ∧ Added g u d b := by
  let ns := Names.collect g
  let owner := ns.modules.get! u.parsed.name.text
  let row := fun (r : Decl) fs => (members d).foldl (collectName ns owner u d r) {a.1 with forwards := fs}
  have finish (r) (fs) (made : rename g u d = .ok r) (before : Includes a.1.forwards fs)
      (request : alias r → (Names.collect g).qualifiedTypes ∧ r.name.text ∈ fs) :
      Grows a (row r fs,a.2.push r) ∧ Added g u d (row r fs,a.2.push r) := by
    have keep : (row r fs).linked.units = a.1.linked.units ∧ (row r fs).forwards = fs := collectNames_preserves _ _
    exact ⟨⟨keep.1.symm,keep.2.symm ▸ before,.push _⟩,r,made,by simp,
      fun f shape called => keep.2.symm ▸ request ((asked shape).symm ▸ called)⟩
  unfold collectDeclaration at run
  dsimp only at run
  split at run <;> rename_i qual
  all_goals
    obtain ⟨r,made,run⟩ := bind_ok run
    have got : rename g u d = .ok r := by simpa only [rename,qual,↓reduceIte] using made
    split at run
    · cases run <;> exact finish r _ got (.push _) (fun _ => ⟨qual,by simp⟩)
    · rename_i direct
      cases run
      refine finish r _ got (.refl _) (fun req => ?_)
      unfold alias at req
      split at req
      · rename_i eq
        exfalso
        apply direct
        exact eq
      · cases req

private def Extends (a b : Collected) := Includes a.linked.units b.linked.units ∧ Includes a.forwards b.forwards
private theorem Extends.refl (a) : Extends a a := ⟨.refl _,.refl _⟩
private theorem Extends.trans (h : Extends a b) (j : Extends b c) : Extends a c := ⟨h.1.trans j.1,h.2.trans j.2⟩

def Present (g : ModuleGraph) (u : UnitSource) (s : Collected) := ∀ d ∈ u.parsed.declarations,
  ∃ r, rename g u d = .ok r ∧ Placed u r s.linked.units ∧ Requested g r s

private theorem Present.more (start : Present g u a) (more : Extends a b) : Present g u b := by
  intro d mem
  obtain ⟨r,run,⟨m,seen,tag,here⟩,req⟩ := start d mem
  exact ⟨r,run,⟨m,more.1 _ seen,tag,here⟩,req.more more.2⟩

private theorem piece (u : UnitSource) (a b) (ok : collectUnit (Names.collect g) a u = .ok b) :
    Extends a b ∧ Present g u b := by
  unfold collectUnit at ok
  obtain ⟨⟨state,ds⟩,each,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨⟨place,fs,_⟩,items⟩ := accumulates (claim := Added g u) each Grows.refl Grows.trans Added.more added
  let mod := {u.parsed with declarations := ds}
  refine ⟨⟨?_,fs⟩,?_⟩
  · change Includes a.linked.units (state.linked.units.push (u.label,mod))
    rw [show state.linked.units = a.linked.units from place.symm]
    exact .push _
  intro d mem
  obtain ⟨r,read,seen,req⟩ := items _ mem
  exact ⟨r,read,⟨mod,by simp [mod],rfl,seen⟩,req⟩

theorem collected (ok : g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok pre) :
    ∀ u ∈ g.modules, Present g u pre :=
  (accumulates (claim := Present g) ok Extends.refl Extends.trans Present.more piece).2

theorem Placed.replace (h : Placed u d source.units) :
    Placed u (Resolve.replace root u.parsed.name.text fw d) (materialize root fw source).units := by
  obtain ⟨m,mem,name,decl⟩ := h
  let mod := {m with declarations := m.declarations.map (Resolve.replace root m.name.text fw)}
  refine ⟨mod,?_,name,?_⟩
  · unfold materialize
    dsimp only
    apply Array.mem_map.mpr
    exact ⟨_,mem,rfl⟩
  · apply Array.mem_map.mpr
    exact ⟨_,decl,by rw [name]⟩

end ViveProofs.Effects.Link
