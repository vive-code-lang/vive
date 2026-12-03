-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Bytes.Client
import ViveProofs.Libraries.Search
import ViveProofs.Libraries.Endian
import ViveProofs.Libraries.UTF8
import ViveProofs.Libraries.Order
import ViveProofs.Libraries.WordSpan
import ViveProofs.Libraries.WordVector
import ViveProofs.Libraries.WordDeque
import ViveProofs.Libraries.WordMap
import ViveProofs.Libraries.WordSet

/-!
# The declared Surface standard library

`load` enumerates the authored modules and captures their lexical imports
and documented providers. `certify` checks every public declaration through
the generated client. `Certificate.checked` gives the concrete functional
certificate for a selected operation. The numeric client instantiates the
full unsigned domain. The two deque iterator constructors are observed
through their lengths inside the producing scope.
-/
namespace ViveProofs.Libraries.Standard
open Vive.Core (Result)
open Supplied (Snapshot Origin)
open System (FilePath)

inductive Module where | be | bytes | deque | hashmap | hashset | le | order | search | utf8 | vector | words
  deriving DecidableEq
def modules : List Module := [.be,.bytes,.deque,.hashmap,.hashset,.le,.order,.search,.utf8,.vector,.words]
theorem covers (m : Module) : m ∈ modules := by cases m <;> decide

inductive Binding : Origin → Type where
  | source : Binding .surface
  | provider (path : String) : Binding .provider
def Binding.load (client core : FilePath) : Binding o → IO (Snapshot o)
  | .source => Snapshot.loadSurface client
  | .provider path => Snapshot.load client (core / path)

structure Family where
  origin : Origin
  binding : Binding origin
  Method : Type
  equality : DecidableEq Method
  spec : Interface Method origin
private def nameFamily {o : Origin} [DecidableEq α] (binding : Binding o) (spec : Interface α o) : Family :=
  ⟨o,binding,α,inferInstance,spec⟩
def family : Module → Family
  | .be => nameFamily .source (Endian.spec .surface .big true)
  | .bytes => nameFamily (.provider "byte_order.vive") Bytes.client
  | .deque => nameFamily (.provider "deque_into_iter.vive") WordDeque.spec
  | .hashmap => nameFamily (.provider "owned_hash_map.vive") WordMap.spec
  | .hashset => nameFamily (.provider "owned_hash_set.vive") WordSet.spec
  | .le => nameFamily .source (Endian.spec .surface .little true)
  | .order => nameFamily .source (Order.moduleSpec .surface Forwarding.fullWord)
  | .search => nameFamily (.provider "search.vive") {Search.spec with forwarding := true}
  | .utf8 => nameFamily (.provider "utf8.vive") (UTF8.spec .provider true)
  | .vector => nameFamily (.provider "vector_transfer.vive") WordVector.spec
  | .words => nameFamily .source (WordSpan.spec .surface true)

structure Source where
  name : Module
  snapshot : Snapshot (family name).origin
abbrev Capture := List Source

def load (surface core : FilePath) : IO Capture := do
  let mut files := []
  for f in ← surface.readDir do
    if f.path.extension != some "vive" then continue
    let name := "std." ++ f.path.fileStem.getD ""
    let some m := modules.find? (fun m => (family m).spec.name == name)
      | throw (IO.userError s!"no functional specification for {name}")
    files := ⟨m,← (family m).binding.load f.path core⟩ :: files
  return files

structure Selected (files : Capture) (m : Module) where
  source : Snapshot (family m).origin
  original : Source.mk m source ∈ files
  proof : Complete source (family m).spec

private def verify (files : Capture) (m : Module) : Result (Selected files m) := do
  for ⟨⟨k,s⟩,present⟩ in files.attach do
    if h : k=m then
      let proof ← @Interface.certify _ _ (family k).equality (family k).spec s
      return h ▸ Selected.mk s present proof
  throw s!"missing {(family m).spec.name}"

structure Certificate (files : Capture) where
  exact : (files.map Source.name).Perm modules
  selected : ∀ m, Selected files m

def certify (files : Capture) : Result (Certificate files) := do
  if h : (files.map Source.name).Perm modules then
    let all ← Interface.collect (verify files) modules
    return ⟨h,fun m => all m (covers m)⟩
  throw "the supplied modules differ from the Surface standard library"

def Certificate.checked (c : Certificate files) (m : Module) (q : (family m).Method) :=
  (c.selected m).proof.checked q
theorem Certificate.declared (c : Certificate files) (m : Module) (name : String) :
    (∃ d ∈ (c.selected m).proof.forwarding.unit.parsed.declarations.toList,
      d.isPublic = true ∧ d.name.text = name ∧ ∃ fn, d.value = .function fn) ↔
      ∃ q, (family m).spec.root q = name := (c.selected m).proof.exact name

def names (m : Module) := (family m).spec.operations.map (family m).spec.root
def inventory (get : Module → List String) := modules.flatMap (fun m => (get m).map ((family m).spec.name,·))
def Certificate.functions (c : Certificate files) := inventory (fun m => (c.selected m).proof.forwarding.names)
theorem Certificate.public_ (c : Certificate files) : c.functions.Perm (inventory names) := by
  have perm (m : Module) : ((c.selected m).proof.forwarding.names.map ((family m).spec.name,·)).Perm
      ((names m).map ((family m).spec.name,·)) := (c.selected m).proof.public_.map _
  unfold functions inventory
  generalize modules=ms
  induction ms with
  | nil => exact .nil
  | cons m ms ih => exact (perm m).append ih

theorem Certificate.moduleCount (c : Certificate files) : files.length=11 := by
  rw [←List.length_map (f:=Source.name),c.exact.length_eq]; rfl
set_option maxRecDepth 4096 in
theorem Certificate.functionCount (c : Certificate files) : c.functions.length=118 := c.public_.length_eq.trans rfl

end ViveProofs.Libraries.Standard
