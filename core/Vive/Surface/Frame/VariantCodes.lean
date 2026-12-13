-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Alternatives
import Vive.Source.HeaderKinds
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame

def variantHead (slice : Substring) : Bool :=
  let slice := (Source.RowHead.after? slice "pub").getD slice
  let slice := (["opaque","sealed","private"].findSome? (Source.RowHead.after? slice)).getD slice
  let slice := (Source.RowHead.after? slice "mobile").getD slice
  Source.RowHead.begins slice ["variant"]

/-- Case ordinals are a dense code family. All three header readers use the
    same arm order as Core's match. An explicit family retains its values. -/
def Codes.includeVariant (codes : Codes) (line : Source.Line) (qualified : String → String := id) : Codes := Id.run do
  let (_,_, "variant" :: raw :: fields) := Source.recordModifiers line.words | return codes
  let name := qualified (raw.splitOn "<").head!
  if codes.direct.contains name then return codes
  let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers fields).fields
  let names := arms.filterMap List.head?
  let .ok group := CodeGroup.read {line with content := .text ["codes",name]}
    #[{line with content := .text names}] | return codes
  return {codes with direct := codes.direct.insert name group}

end Vive.Surface.Frame
