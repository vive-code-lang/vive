-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Supplied

/-! Provider-bound declarations acquire a concrete body when a client
    invokes them. Construct a client with one forwarding call per public
    function of a captured module, then use the ordinary import resolver,
    compiler, retained catalog and root selector on that same capture. -/
namespace ViveProofs.Libraries
open Vive.Core (Result)
open Vive.Surface (ParsedModule UnitSource FunctionDecl TypeRef ParamDecl)

private def functions (m : ParsedModule) : List (String × FunctionDecl) :=
  m.declarations.toList.filterMap fun d => match d.isPublic,d.value with
    | true,.function f => some (d.name.text,f)
    | _,_ => none

private def qualify (m : ParsedModule) (name : String) :=
  if m.declarations.any (fun d => d.name.text == name) then "lib." ++ name else name

private def spelling (m : ParsedModule) : TypeRef → String
  | .named n => qualify m n.text
  | .host n => "host " ++ qualify m n.text
  | .result a b => "Result[" ++ qualify m a.text ++ "," ++ qualify m b.text ++ "]"

private def parameter (m : ParsedModule) (p : ParamDecl) :=
  let mode := if p.mode == .value then "" else p.mode.spelling ++ " "
  mode ++ p.name.text ++ (p.type.map (":" ++ spelling m ·)).getD ""

private def forward (m : ParsedModule) (name : String) (f : FunctionDecl) :=
  let params := String.intercalate "," (f.params.toList.map (parameter m))
  let args := String.intercalate "," (f.params.toList.map (·.name.text))
  let result := (f.result.map ("->" ++ spelling m ·)).getD ""
  "pub " ++ name ++ "(" ++ params ++ ")" ++ result ++ " { return lib." ++ name ++ "(" ++ args ++ "); }"

private def original (s : Supplied.Snapshot) : Result UnitSource := do
  let graph ← Vive.Surface.ModuleGraph.restore s.client s.documents
  return graph.modules[0]!

structure Forwarding (s : Supplied.Snapshot) where
  unit : UnitSource
  restored : original s = .ok unit

def Forwarding.parse (s : Supplied.Snapshot) : Result (Forwarding s) :=
  match h : original s with
  | .error e => .error e
  | .ok unit => .ok ⟨unit,h⟩

namespace Forwarding

theorem capture (f : Forwarding s) : ∃ graph, Vive.Surface.ModuleGraph.restore s.client s.documents = .ok graph ∧
    graph.modules[0]! = f.unit := by
  have restored := f.restored
  unfold original at restored
  cases e : Vive.Surface.ModuleGraph.restore s.client s.documents with
  | error reason => rw [e] at restored; contradiction
  | ok g =>
    rw [e] at restored
    exact ⟨g,rfl,Except.ok.inj restored⟩

def moduleName (f : Forwarding s) := f.unit.parsed.name.text
def names (f : Forwarding s) := (functions f.unit.parsed).map Prod.fst

theorem declared (f : Forwarding s) (name : String) :
    name ∈ f.names ↔ ∃ d ∈ f.unit.parsed.declarations.toList,
      d.isPublic = true ∧ d.name.text = name ∧ ∃ fn, d.value = .function fn := by
  simp only [names,functions,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨_,⟨d,mem,h⟩,eq⟩
    split at h <;> try contradiction
    rename_i fn pub callable
    cases h
    exact ⟨d,mem,pub,eq,fn,callable⟩
  · rintro ⟨d,mem,pub,rfl,fn,e⟩
    exact ⟨(d.name.text,fn),⟨d,mem,by rw [pub,e]⟩,rfl⟩

def source (f : Forwarding s) :=
  let m := f.unit.parsed
  let names := functions m
  "module library_client;\nimport " ++ f.moduleName ++ " as lib;\n" ++
    String.intercalate "\n" (names.map fun (n,fn) => forward m n fn)

def importLabel (f : Forwarding s) :=
  ((System.FilePath.mk (f.moduleName.replace "." "/")).withExtension "vive").toString

private def longest : List String → String
  | [] => ""
  | s::ss =>
    let tail := longest ss
    if s.length < tail.length then tail else s

private theorem length_bound {n : String} {ns : List String} (h : n ∈ ns) : n.length ≤ (longest ns).length := by
  induction ns with
  | nil => simp at h
  | cons s ss ih =>
    have le : n.length ≤ s.length ∨ n.length ≤ (longest ss).length := by
      rcases List.mem_cons.mp h with rfl | tail
      · exact .inl (Nat.le_refl _)
      · exact .inr (ih tail)
    simp only [longest]
    split <;> omega

private def used (f : Forwarding s) := f.importLabel :: s.client.logicalFiles.toList.map Prod.fst ++ s.documents.keys
private def label (f : Forwarding s) :=
  if "<library-client>.vive" ∈ f.used then longest f.used ++ ".client.vive" else "<library-client>.vive"

private theorem fresh (f : Forwarding s) : f.label ∉ f.used := by
  unfold label
  split
  · intro h
    have le := length_bound h
    rw [String.length_append] at le
    have : 0 < ".client.vive".length := by decide
    omega
  · assumption

def client (f : Forwarding s) : Supplied.Snapshot :=
  let root := f.label
  let files := s.client.logicalFiles.push (f.importLabel,f.unit.path) |>.push (root,root)
  ⟨s.library,⟨root,files⟩,s.documents.insert root f.source⟩

@[simp] theorem supplied (f : Forwarding s) : f.client.library = s.library := rfl

theorem injected (f : Forwarding s) : f.client.documents[f.client.client.entry]? = some f.source := by
  simp [client]

theorem retained {file text : String} (f : Forwarding s) (h : s.documents[file]? = some text) : f.client.documents[file]? = some text := by
  have used_ : file ∈ f.used := by
    have here : file ∈ s.documents := by
      by_cases yes : file ∈ s.documents
      · exact yes
      · rw [Std.HashMap.getElem?_eq_none yes] at h; contradiction
    simp [used,here]
  have ne : f.label ≠ file := fun eq => f.fresh (eq.symm ▸ used_)
  simp [client,Std.HashMap.getElem?_insert,ne,h]

end Forwarding

end ViveProofs.Libraries
