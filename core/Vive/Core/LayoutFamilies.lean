import Vive.Core.ByteLayout
import Vive.SourceSlots.Names

/-! Finite, named byte-layout parameters for ordinary map declarations. -/
namespace Vive.Core

open Vive.SourceSlots (identifier)

structure LayoutSet where
  name : String
  layouts : List (String × ByteLayout)

def LayoutSet.add (layouts : List (String × ByteLayout)) (entry : String) : Result (List (String × ByteLayout)) := do
  let [tag, layout] := entry.splitOn ":" | throw s!"expected tag:layout, got '{entry}'"
  let tag ← identifier tag
  if (layouts.lookup tag).isSome then throw s!"duplicate layout tag '{tag}'"
  return (tag, ← ByteLayout.parse layout) :: layouts

def LayoutSet.parse (words : List String) : Result LayoutSet := do
  let "layouts" :: name :: entries := words | throw "expected 'layouts Name tag:layout ...'"
  if entries.isEmpty then throw s!"empty layout set '{name}'"
  let layouts ← entries.foldlM LayoutSet.add []
  return ⟨← identifier name, layouts.reverse⟩

namespace LayoutFamily

abbrev Choice := List (String × (String × ByteLayout))

structure Assignments where
  variants : List Choice := [[]]
  bound : List String := []

def add (sets : List LayoutSet) (s : Assignments) (slot : String) : Result Assignments := do
  match slot.splitOn ":" with
  | [_] => pure s
  | [param, domain] =>
    let param ← identifier param
    if s.bound.contains param then throw s!"duplicate layout parameter '{param}'"
    if (ByteLayout.parse param).isOk then throw s!"'{param}' is a concrete byte layout"
    let some set := sets.find? (·.name == domain) | throw s!"unknown layout set '{domain}'"
    let vars := s.variants.flatMap fun soFar => set.layouts.map fun v => (param, v) :: soFar
    return ⟨vars,param::s.bound⟩
  | _ => throw s!"expected layout or parameter:set, got '{slot}'"

def choices (sets : List LayoutSet) (slots : List String) : Result (List Choice) := do
  return (← slots.foldlM (add sets) {}).variants

def resolve (bindings : Choice) (token : String) : Result ByteLayout := do
  if let some (_, layout) := bindings.lookup ((token.splitOn ":").headD token) then return layout
  ByteLayout.parse token

def name (bindings : Choice) (source : String) :=
  bindings.foldl (fun n (p, tag, _) => n.replace ("{" ++ p ++ "}") tag) source

def specialize (source input output : String) (bindings : Choice) : Result (String × ByteLayout × Option ByteLayout) := do
  let expanded := name bindings source
  let dst ← resolve bindings output
  let src ← if input == "inplace" then pure dst else resolve bindings input
  return (← identifier expanded, src, if input == "inplace" then none else some dst)

end LayoutFamily

/-- Only a procedure's name can interpolate a layout's tag. Its source and
    destination are resolved as ByteLayouts before ordinary map elaboration. -/
def layoutInstances (sets : List LayoutSet) (name input output : String) :
    Result (List (String × ByteLayout × Option ByteLayout)) := do
  (← LayoutFamily.choices sets [input, output]).mapM (LayoutFamily.specialize name input output)

end Vive.Core
