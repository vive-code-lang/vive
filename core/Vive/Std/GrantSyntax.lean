-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Grants
import Vive.Std.Manifest

/-! Read the standard protocol markers used in a physical signature
    or explicit cut. The inspection interface uses the same state
    names to report the granted authority. -/
namespace Vive.Std.GrantSyntax

def publicationName : AtomicLibrary.Ty → String
  | .root => "root" | .writer => "writer" | .reader => "reader"
  | .granted => "granted" | .observed => "observed"

def transactionName : ProtocolLibrary.Ty → String
  | .empty => "empty" | .settled => "settled"
  | .live .fresh => "fresh" | .live .uncertain => "uncertain"
  | .live .committed => "committed" | .live .abandoned => "abandoned"

def sideName : Core.IR.GrantSide → String
  | .left => "left" | .right => "right" | .split => "split"

def grantWords (g : Core.IR.Grants) : List String :=
  (if g.ends.tx then ["@tx"] else []) ++ (if g.ends.rx then ["@rx"] else []) ++
  g.publication.toList.map ("@pub:" ++ publicationName ·) ++
  g.transaction.toList.map ("@txn:" ++ transactionName ·)

def splitRights (imports : List Library) (words : List String) : Except String (List String × Channel.Rights) := do
  let (ends, slots) := words.partition (·.startsWith "@")
  if let some name := ends.find? (fun n => n != "@tx" && n != "@rx") then
    throw s!"unknown channel endpoint '{name}'"
  unless ends.isEmpty do Library.channel.requireImport imports
  unless ends.Nodup do throw "a channel endpoint is named twice"
  if slots.contains "-" && slots != ["-"] then throw "'-' cannot be mixed with slot names"
  return (if slots == ["-"] then [] else slots, ⟨ends.contains "@tx", ends.contains "@rx"⟩)

def extract (imports : List Library) (lib : Library) (marker : String) (ws : List String) :
    Except String (List String × Option String) := do
  let (marked,rest) := ws.partition (·.startsWith marker)
  match marked with
  | [] => pure (rest, none)
  | [one] => lib.requireImport imports; pure (rest, some (one.drop marker.length))
  | _ => throw s!"duplicate '{marker}' capability"

def markers (imports : List Library) (words : List String) : Except String (List String × Option String × Option String) := do
  let (ws,pub) ← extract imports .publication "@pub:" words
  let (rest,txn) ← extract imports .transaction "@txn:" ws
  return (if rest.isEmpty then ["-"] else rest,pub,txn)

def named (category : String) (name : α → String) (items : List α) (s : String) : Except String α :=
  (items.find? (name · == s)).elim (.error s!"unknown {category} '{s}'") .ok

def publication := named "publication state" publicationName [.root,.writer,.reader,.granted,.observed]
def transaction := named "transaction state" transactionName [.live .fresh,.live .uncertain,.live .committed,.live .abandoned,.empty,.settled]
def side := named "capability cut" sideName [.left,.right,.split]

def signaturePart (imports : List Library) (words : List String) := do
  let (rest,a,p) ← markers imports words
  return (rest,← a.mapM publication,← p.mapM transaction)

end Vive.Std.GrantSyntax

namespace Vive.Std.Primitives
open GrantSyntax

def grants (imports : List Library) (words : List String) : Except String Core.IR.Grants := do
  let (remaining,a,p) ← signaturePart imports words
  let (_,ends) ← splitRights imports remaining
  return ⟨ends,a,p⟩

def grantCut? (imports : List Library) (words : List String) : Except String (Option Core.IR.GrantCut) := do
  if words.isEmpty then return none
  let (rest,a,p) ← markers imports words
  let (slots,ends) ← splitRights imports rest
  unless slots.isEmpty do throw "a protocol cut takes only capability names"
  return some ⟨ends,← side (a.getD "left"),← side (p.getD "left")⟩

end Vive.Std.Primitives

