-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! The declaration forms whose indented bodies use Surface tokens. -/
namespace Vive.Source

def Bodies.logicalHead (s : Substring) :=
  ["fn ","private fn ","policy fn ","extern ","pub extern "].any fun k => (s.dropPrefix? k.toSubstring).isSome

end Vive.Source

namespace Vive.Surface.Frame.Interface

def keywords := ["interface", "impl", "dynamic"]

def starts (s : Substring) :=
  let row := (s.dropPrefix? "private ".toSubstring).getD s
  (row.dropPrefix? "impl<".toSubstring).isSome || keywords.any fun k => (row.dropPrefix? (k ++ " ").toSubstring).isSome

end Vive.Surface.Frame.Interface
