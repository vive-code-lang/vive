-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Source

def privateMemberMessage (kind name location : String)
    (remedy := "Expose a public wrapper in the declaring module.") : String :=
  s!"{kind} '{name}' is private to its module (declared at {location}). {remedy}"

def ambiguousPeerMessage (name : String) :=
  s!"ambiguous private procedure '{name}' granted by multiple imported files"

end Vive.Source
