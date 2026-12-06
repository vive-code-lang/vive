-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.Surface.Frame

def privateStem := "vvlocal_"
private def privatePrefix := "#`local_"

def privateName (text : String) := text.startsWith privatePrefix

def placeName (text : String) := Identifier.valid text || privateName text

/-- Only marked tokens use this lexical namespace. An unescaped
    backtick cannot occur in a quoted symbol. Equal prefix widths
    preserve the column distances used by adjacent selectors. -/
def privateSymbol (text : String) := privatePrefix ++ text.drop privateStem.length

end Vive.Surface.Frame
