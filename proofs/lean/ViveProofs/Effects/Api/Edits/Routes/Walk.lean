-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Routes.Arguments
import ViveProofs.Effects.Api.Edits.Terminal

/-! A procedure's exported signature follows a finite
    chain from its authored slot. The chain records the
    immediate target and the labels removed at each alias. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

inductive Action where
  | direct (sig : Form)
  | alias (next : String) (labels : List String)

def action (g : ModuleGraph) (u : UnitSource) (f : FunctionDecl) :=
  match f.body with
  | .forwarding t bs => Action.alias (Link.Directory.address g u false t.text) (labels bs)
  | _ => .direct (Link.Directory.expected g u f)

def Item (g : ModuleGraph) (key : String) (res : Action) :=
  ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, ∃ f, d.value = .function f ∧ Link.key g u d = key ∧ action g u f = res

inductive Walk (g : ModuleGraph) : String → Form → Prop where
  | terminal (here : Item g key (.direct s)) : Walk g key s
  | forward (here : Item g key (.alias target args)) (tail : Walk g target s) : Walk g key (cut args s)

theorem Item.unique (load : ModuleGraph.restore c docs = .ok g) (a : Item g k x) (b : Item g k y) : x = y := by
  obtain ⟨u,mem,d,found,f,frm,k₁,rfl⟩ := a
  obtain ⟨v,seen,q,has,fn,val,k₂,rfl⟩ := b
  have distinct := (Parser.Capture.restore_provenance load).namesUnique
  have proc := (Link.restored_names load mem).unique distinct mem found frm
  obtain ⟨owner,decl⟩ := proc v seen q has q.name (by simp [Link.symbols,val]) (k₂.trans k₁.symm)
  have id_ := Link.unique_key (fun z : UnitSource => z.parsed.name.text) _ distinct (Array.mem_toList.mpr seen) (Array.mem_toList.mpr mem) owner
  cases id_
  cases decl
  cases DeclValue.function.inj (frm.symm.trans val)
  rfl

theorem Walk.unique (load : ModuleGraph.restore c docs = .ok g) (a : Walk g key x) (b : Walk g key y) : x = y := by
  induction a generalizing y with
  | terminal here =>
    cases b with
    | terminal dest => exact Action.direct.inj (Item.unique load here dest)
    | forward dest _ => cases Item.unique load here dest
  | forward here _ ih =>
    cases b with
    | terminal dest => cases Item.unique load here dest
    | forward dest tail =>
      obtain ⟨rfl,rfl⟩ := Action.alias.inj (Item.unique load here dest)
      rw [ih tail]

inductive Visits (g : ModuleGraph) : String → String → Prop where
  | head : Visits g k k
  | tail (step : Item g key (.alias target args)) (rest : Visits g target n) : Visits g key n

def Retains (g h : ModuleGraph) (key : String) := ∀ n, Visits g key n → ∀ a, Item g n a → Item h n a

theorem Walk.transport (run : Walk g n s) (kept : Retains g h n) : Walk h n s := by
  induction run with
  | terminal a => exact .terminal (kept _ .head _ a)
  | forward a _ ih => exact .forward (kept _ .head _ a) (ih (fun _ v => kept _ (.tail a v)))

end ViveProofs.Effects.Api.Edits.Routes
