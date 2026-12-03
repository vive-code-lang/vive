-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Placement
import ViveProofs.Effects.Origins

namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Symbols (canonical outputName forwarding rename)
open Generation (InBody)

def key (g : ModuleGraph) (u : UnitSource) (d : Decl) := canonical g.root u.parsed.name.text d.name.text

def symbols (d : Decl) : Array Token :=
  match d.value with
  | .function _ => #[d.name]
  | .projection names _ => names
  | _ => #[]

/-- Every procedure with this canonical symbol denotes the same
    source declaration in the same module. -/
def Unique (g : ModuleGraph) (u : UnitSource) (d : Decl) :=
  ∀ v ∈ g.modules, ∀ e ∈ v.parsed.declarations, ∀ t ∈ symbols e,
    canonical g.root v.parsed.name.text t.text = key g u d →
    v.parsed.name.text = u.parsed.name.text ∧ e = d

abbrev Collect (g : ModuleGraph) (pre : Collected) :=
  g.modules.foldlM (collectUnit (Names.collect g)) {} = .ok pre

private theorem Unique.selected (only : Unique g u d) (qualified : (Names.collect g).qualifiedTypes)
    (run : Collect g pre) (made : rename g u d = .ok renamed) (found : renamed.value = .function fn)
    (walk : Forward.Resolves .derived pre.all (key g u d) target) :
    (pre.all.get! (key g u d)).decl = renamed ∧ target.typeParameters = fn.typeParameters := by
  obtain ⟨source,shape,params⟩ := walk.procedure
  obtain ⟨v,vm,e,em,f,val,name,read,_⟩ := Forward.chosen qualified run shape
  obtain ⟨module_,same⟩ := only v vm e em e.name (by simp [symbols,val]) name
  have equal : rename g v e = rename g u d := by simp only [rename,module_,same]
  have selected := Except.ok.inj (read.symm.trans (equal.trans made))
  rw [selected,found] at shape
  cases DeclValue.function.inj shape
  exact ⟨selected,params⟩

/-- A forwarder has a finite resolution through the canonical table.
    The head is the renamed source declaration, and the terminal
    declaration supplies the signature's effects. -/
def Forwarded (g : ModuleGraph) (u : UnitSource) (d : Decl) (out : FunctionDecl) :=
  let n := key g u d
  ∃ pre, Collect g pre ∧ rename g u d = .ok (pre.all.get! n).decl ∧ Forward.Alias pre.all n ∧
    Forward.Resolves .derived pre.all n out ∧ Forward.FromLeaf g pre.all n out

def Renamed (g : ModuleGraph) (u : UnitSource) (d : Decl) (fn : FunctionDecl) :=
  ∃ r, rename g u d = .ok r ∧ r.value = .function fn

structure Origin (g : ModuleGraph) (u : UnitSource) (d : Decl) (source out : FunctionDecl) : Prop where
  parameters : out.typeParameters = source.typeParameters
  scopes : InBody source.body ↔ InBody out.body
  direct : Forward.Terminal source → out.effects = source.effects
  renamed : Forward.Terminal source → Renamed g u d out
  chain : forwarding source → Forwarded g u d out

theorem Origin.self (no : ¬forwarding src) (ren : Renamed g u d src) : Origin g u d src src :=
  ⟨rfl,Iff.rfl,fun _ => rfl,fun _ => ren,fun h => (no h).elim⟩

theorem same_name (root module_ state d) : (Resolve.replace root module_ state d).name = d.name := by
  cases h : state.resolved[d.name.text]? <;> simp only [Resolve.replace,Resolve.forwardedDecl,h]
  all_goals repeat' first | rfl | split

theorem unreplaced (none_ : state.resolved[d.name.text]? = none) :
    (Resolve.replace root module_ (state : ForwardState) (d : Decl)).value = d.value := by
  unfold Resolve.replace Resolve.forwardedDecl
  simp only [none_]
  repeat' first | rfl | split

private theorem direct (only : Unique g u d) (qualified : (Names.collect g).qualifiedTypes)
    (run : Collect g pre) (checked : Forward.Valid .derived pre.all pre.forwards state)
    (made : rename g u d = .ok renamed) (name : renamed.name.text = key g u d)
    (shape : renamed.value = .function fn) (final_ : Forward.Terminal fn) :
    (Resolve.replace g.root u.parsed.name.text state renamed).value = .function fn := by
  cases h : state.resolved[renamed.name.text]? with
  | none => exact (unreplaced h).trans shape
  | some target =>
    have resolved := checked.1 _ _ h
    rw [name] at resolved
    have table := (only.selected qualified run made shape resolved).1
    have agrees := resolved.unique (.direct (by rw [table,shape]) final_)
    rw [Forward.replaces h,agrees]

private theorem single_return (call : Forward.CallsAt fn site target) : ¬InBody fn.body := by
  obtain ⟨args,shape⟩ := call
  rw [shape]
  rintro ⟨st,mem,task⟩
  have eq : st = .ret site (some (.call target args)) := by simpa using mem
  subst st
  rw [Generation.scope_iff] at task
  simp [Generation.subblocks] at task

theorem resolved (only : Unique g u d) (qualified : (Names.collect g).qualifiedTypes)
    (run : Collect g pre) (checked : Forward.Valid .derived pre.all pre.forwards state)
    (head : Symbols.Header (outputName g u d) d f r) (made : rename g u d = .ok r) (req : Requested g r pre) :
    ∃ fn, (Resolve.replace g.root u.parsed.name.text state r).value = .function fn ∧ Origin g u d f fn := by
  obtain ⟨symbol,_,_,raw,shape,params,annotation,form,task⟩ := head
  have name : r.name.text = key g u d := symbol.trans (by simp [outputName,key,qualified])
  by_cases forward : forwarding f
  · have ready : forwarding raw := form.symm ▸ forward
    obtain ⟨target,bindings,link⟩ := (Symbols.route raw).mp ready
    have pending := (req raw shape ready).2
    rw [name] at pending
    obtain ⟨fn,walk,memo⟩ := checked.2 _ pending
    obtain ⟨entry,header⟩ := only.selected qualified run made shape walk
    have selected : (pre.all.get! (key g u d)).decl.value = .function raw := by rw [entry,shape]
    have route : Forward.Alias pre.all (key g u d) := ⟨raw,target,bindings,selected,link⟩
    have hit : state.resolved[r.name.text]? = some fn := by rw [name]; exact memo route
    obtain ⟨_,_,_,body⟩ := walk.immediate selected link
    have no : ¬InBody f.body := fun h => by have := task.mp h; simp [InBody,link] at this
    have nonterminal : ¬ Forward.Terminal f := fun h => (Symbols.terminal _).mp h forward
    refine ⟨fn,Forward.replaces hit,header.trans params,iff_of_false no (single_return body),
      fun h => (nonterminal h).elim,fun h => (nonterminal h).elim,fun _ => ?_⟩
    exact ⟨pre,run,entry.symm ▸ made,route,walk,Forward.source qualified run walk⟩
  · have final_ := (Symbols.terminal _).mpr (show ¬forwarding raw from form.symm ▸ forward)
    exact ⟨raw,direct only qualified run checked made name shape final_,params,task,
      fun _ => annotation,fun _ => ⟨r,made,shape⟩,fun h => (forward h).elim⟩

end ViveProofs.Effects.Link
