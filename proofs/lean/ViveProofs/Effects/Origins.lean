-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Visibility
import ViveProofs.Effects.Memo
import ViveProofs.Effects.Symbols

/-! Origin of an effect annotation used by the linked forwarder. -/
namespace ViveProofs.Effects.Forward
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)

theorem renamed_annotation (typed : declaration ns owner d = .ok renamed)
    (function_ : renamed.value = .function f) :
    ∃ original, d.value = .function original ∧ f.effects = original.effects := by
  unfold declaration at typed
  dsimp only at typed
  split at typed
  all_goals
    repeat' first
      | simp only [pure_bind] at typed
      | obtain ⟨_,_,typed⟩ := bind_ok typed
      | split at typed
      | contradiction
    all_goals
      cases Except.ok.inj typed
      first | contradiction | cases DeclValue.function.inj function_
      all_goals simp [‹d.value = .function _›]

/-- Identify the original module and declaration that supplies the
    annotation of the canonical terminal function. -/
def Original (g : ModuleGraph) (name : String) (fn : FunctionDecl) :=
  ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, ∃ f,
    d.value = .function f ∧ (Names.collect g).canonical u.parsed.name.text d.name.text false = name ∧
    fn.effects = f.effects

/-- The original declaration selected in the linker's canonical table.
    The declaration reader also determines its translated body. -/
def Chosen (g : ModuleGraph) (name : String) (entry : Decl) (fn : FunctionDecl) :=
  ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, ∃ f,
    d.value = .function f ∧ (Names.collect g).canonical u.parsed.name.text d.name.text false = name ∧
    Symbols.rename g u d = .ok entry ∧ fn.effects = f.effects

theorem Chosen.original (h : Chosen g key entry f) : Original g key f := by
  obtain ⟨u,hu,d,hd,raw,shape,name,_,effects⟩ := h
  exact ⟨u,hu,d,hd,raw,shape,name,effects⟩

private def Origin (g : ModuleGraph) (s : Collected) := ∀ (k : String) a fn,
  s.all[k]? = some a → a.decl.value = .function fn → Chosen g k a.decl fn

private theorem fold {α β : Type} {xs : Array α} {a b : β} {p : β → Prop} {fn : β → α → Except String β}
    (done : xs.foldlM fn a = .ok b) (initial : p a)
    (step : ∀ item ∈ xs, ∀ before after, fn before item = .ok after → p before → p after) : p b := by
  rw [←Array.foldlM_toList] at done
  simp only [←Array.mem_toList] at step
  generalize xs.toList = ys at *
  induction ys generalizing a with
  | nil => cases Except.ok.inj done; exact initial
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,act,done⟩ := bind_ok done
    exact ih (step _ List.mem_cons_self _ _ act initial) done
      (fun i hi => step i (List.mem_cons_of_mem _ hi))

private theorem foldPure {α β : Type} {xs : Array α} {a : β} {p : β → Prop}
    {fn : β → α → β} (initial : p a)
    (step : ∀ item ∈ xs, ∀ before, p before → p (fn before item)) : p (xs.foldl fn a) := by
  rw [←Array.foldl_toList]
  simp only [←Array.mem_toList] at step
  generalize xs.toList = ys at *
  induction ys generalizing a with
  | nil => exact initial
  | cons x xs ih =>
    exact ih (step _ List.mem_cons_self _ initial) (fun i hi => step i (List.mem_cons_of_mem _ hi))

private theorem issued (h : Origin g before) (unit : u ∈ g.modules) (d_ : d ∈ u.parsed.declarations)
    (own : owner = (Names.collect g).modules.get! u.parsed.name.text)
    (typed : declaration (Names.collect g) owner d = .ok renamed)
    (label : t ∈ members d) (qualified : (Names.collect g).qualifiedTypes) :
    Origin g (collectName (Names.collect g) owner u d renamed before t) := by
  intro key entry fn found func
  let name := (Names.collect g).canonical u.parsed.name.text t.text (isType d.value)
  simp only [collectName,qualified,↓reduceIte,Std.HashMap.getElem?_insert] at found
  by_cases yes : name = key
  · simp [name,yes] at found
    cases found
    obtain ⟨val,eq,same⟩ := renamed_annotation typed func
    have : t = d.name := by simpa [members,eq] using label
    refine ⟨u,unit,d,d_,val,eq,?_,?_,same⟩
    · simpa [name,this,eq,isType] using yes
    · simpa only [Symbols.rename,if_pos qualified,←own] using typed
  · exact h key entry fn (by simpa [name,yes] using found) func

private theorem one (h : Origin g before.1) (unit : u ∈ g.modules) (d_ : d ∈ u.parsed.declarations)
    (own : owner = (Names.collect g).modules.get! u.parsed.name.text)
    (qualified : (Names.collect g).qualifiedTypes)
    (ok : collectDeclaration (Names.collect g) owner u before d = .ok after) : Origin g after.1 := by
  simp only [collectDeclaration,qualified,↓reduceIte] at ok
  obtain ⟨_,typed,ok⟩ := bind_ok ok
  split at ok <;> obtain ⟨_,_,ok⟩ := bind_ok ok <;> cases Except.ok.inj ok
  all_goals
    apply foldPure (p := Origin g)
    · exact h
    · exact fun _ label _ start => issued start unit d_ own typed label qualified

private theorem origin (qualified : (Names.collect g).qualifiedTypes)
    (done : g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok out) : Origin g out := by
  refine fold done (by simp [Origin]) (fun u hu before after item initial => ?_)
  unfold collectUnit at item
  obtain ⟨⟨s,_⟩,each,item⟩ := bind_ok item
  cases Except.ok.inj item
  have h := fold (p := fun a => Origin g a.1) each initial
    (fun d hd _ _ made good => one good hu hd rfl qualified made)
  exact h

theorem chosen (qualified : (Names.collect g).qualifiedTypes)
    (collect : g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok pre)
    (shape : (pre.all.get! n).decl.value = .function fn) : Chosen g n (pre.all.get! n).decl fn := by
  have mem := hasFunction shape
  refine origin qualified collect _ _ _ ?_ shape
  rw [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_eq_some_getElem (h' := mem)]
  rfl

def FromLeaf (g : ModuleGraph) (ds : Declarations) (name : String) (forwarder : FunctionDecl) :=
  ∃ leaf target, (name = leaf ∨ Below ds leaf name) ∧
    (ds.get! leaf).decl.value = .function target ∧ Terminal target ∧
    Inherits forwarder target ∧ Original g leaf target

theorem source (qualified : (Names.collect g).qualifiedTypes)
    (collect : g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok pre)
    (alias : Resolves .derived pre.all n f) : FromLeaf g pre.all n f := by
  obtain ⟨leaf,target,path,_,hit,final_,copy⟩ := alias.origin
  exact ⟨leaf,target,path.imp_left Eq.symm,hit,final_,copy,(chosen qualified collect hit).original⟩

/-- Every function inserted by forward expansion in the linked units
    takes its annotation from an authored terminal declaration. -/
theorem linked (ok : linkGraph g hasLibrary = .ok out) (qualified : (Names.collect g).qualifiedTypes) :
    ∃ pre : Collected, ∃ state, g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok pre ∧
      collectForwards pre.all pre.forwards = .ok state ∧ out = materialize g.root state pre.linked ∧
      ∀ (name : String) fn, state.resolved[name]? = some fn → FromLeaf g pre.all name fn := by
  obtain ⟨pre,state,first,done,actual⟩ := member ok qualified
  exact ⟨pre,state,first,done,actual,fun _ _ hit => source qualified first ((valid done).1 _ _ hit)⟩

theorem replaces (done : state.resolved[d.name.text]? = some f) :
    (replace root moduleName (state : ForwardState) (d : Decl)).value = .function f := by
  unfold replace forwardedDecl
  simp only [done]
  split <;> rfl

end ViveProofs.Effects.Forward
