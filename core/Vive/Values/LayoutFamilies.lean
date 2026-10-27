import Vive.Values.ByteLayout
import Vive.SourceSlots

/-! Finite, named byte-layout parameters for ordinary map declarations. -/
namespace Vive.Values

open Vive.SourceSlots (identifier)

structure LayoutSet where
  name : String
  layouts : List (String × ByteLayout)

def LayoutSet.parse (words : List String) : Result LayoutSet := do
  let "layouts" :: name :: entries := words | throw "expected 'layouts Name tag:layout ...'"
  if entries.isEmpty then throw s!"empty layout set '{name}'"
  let mut layouts := []
  for entry in entries do
    let [tag, layout] := entry.splitOn ":" | throw s!"expected tag:layout, got '{entry}'"
    let tag ← identifier tag
    if (layouts.lookup tag).isSome then throw s!"duplicate layout tag '{tag}'"
    layouts := (tag, ← ByteLayout.parse layout) :: layouts
  return ⟨← identifier name, layouts.reverse⟩

private abbrev Choice := List (String × (String × ByteLayout))

private def choices (sets : List LayoutSet) (slots : List String) : Result (List Choice) := do
  let mut variants : List Choice := [[]]
  let mut bound := []
  for slot in slots do
    match slot.splitOn ":" with
    | [_] => pure ()
    | [param, domain] =>
      let param ← identifier param
      if bound.contains param then throw s!"duplicate layout parameter '{param}'"
      if (ByteLayout.parse param).isOk then throw s!"'{param}' is a concrete byte layout"
      let some set := sets.find? (·.name == domain) | throw s!"unknown layout set '{domain}'"
      variants := variants.flatMap fun soFar => set.layouts.map fun v => (param, v) :: soFar
      bound := param :: bound
    | _ => throw s!"expected layout or parameter:set, got '{slot}'"
  return variants

private def resolveLayout (bindings : Choice) (token : String) : Result ByteLayout := do
  if let some (_, layout) := bindings.lookup ((token.splitOn ":").headD token) then return layout
  ByteLayout.parse token

/-- Only a procedure's name can interpolate a layout's tag. Its source and
    destination are resolved as ByteLayouts before ordinary map elaboration. -/
def layoutInstances (sets : List LayoutSet) (name input output : String) :
    Result (List (String × ByteLayout × Option ByteLayout)) := do
  (← choices sets [input, output]).mapM fun bindings => do
    let expanded := bindings.foldl (fun n (p, tag, _) => n.replace ("{" ++ p ++ "}") tag) name
    let dst ← resolveLayout bindings output
    let src ← if input == "inplace" then pure dst else resolveLayout bindings input
    return (← identifier expanded, src, if input == "inplace" then none else some dst)

end Vive.Values
