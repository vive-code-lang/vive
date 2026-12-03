-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Plan
import Vive.C.Preprocessor

/-! Read the entire service main under either setting of VIVE_OBSERVE.
Each accepted line identifies a concrete declaration, call, status
test, copy, reporter or disposal. -/
namespace Vive.C.Service.Parser
abbrev Lines := List String
abbrev Read := StateT Lines (Except String)

def preprocess (text : String) (observe : Bool) : Option Lines := do
  let defs := [("VIVE_OBSERVE",if observe then "1" else "0")]
  let src ← Preprocessor.selectFrom {builtin := fun _ => none} defs text
  guard (src.names == ["VIVE_OBSERVE"] && src.macros == defs && src.includes.isEmpty)
  return src.lines

private def inside? (left right text : String) : Option String := do
  guard (text.startsWith left && text.endsWith right && left.length + right.length ≤ text.length)
  return (text.drop left.length).dropRight right.length

private def decimal? (raw : String) : Option Nat := do
  let n ← raw.toNat?
  guard (toString n == raw)
  return n

private def number? (left right text : String) := (inside? left right text).bind decimal?
private def csv (xs : String) := if xs.isEmpty then [] else xs.splitOn ", "

private def boolean? : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

private def channel? (line : String) : Option (Bool × Bool) := do
  let [tx,rx] := csv (← inside? "vive_channel_init(" ");" line) | none
  return (← boolean? tx,← boolean? rx)

private def slot? (line : String) : Option Argument :=
  if let some i := number? "uint64_t slot" " = {0};" line then some ⟨i,.word⟩
  else if let some i := number? "vv_owner slot" " = {0};" line then some ⟨i,.owner⟩
  else none

private def bankArgs? (raw : String) : Option (Option (List Nat) × String) := do
  if raw == "NULL" then return (some [],"")
  let begin_ := "(struct vive_row *[]){"
  if !raw.startsWith begin_ then return (none,raw)
  let [args,rest] := (raw.drop begin_.length).splitOn "}, " | none
  return (some (← (csv args).mapM (number? "&rows[" "]")),rest)

private def worker? (line : String) : Option Invocation := do
  let text ← inside? "int status = " ");" line
  let symbol := text.takeWhile (· != '(')
  guard (Scalar.Lexer.identifier symbol && symbol.length < text.length)
  let (rows,args) ← bankArgs? (text.drop (symbol.length+1))
  return ⟨symbol,rows,← (csv args).mapM (number? "&slot" "")⟩

private def disposal? (line : String) : Option Cleanup :=
  ((number? "vive_dispose(rows, " ");" line).map .rows).orElse fun _ =>
    (number? "vive_forget_saved(&rows[" "]);" line).map .saved

private def mask? (name line : String) : Option (List Bool) := do
  let fields ← inside? ("static const unsigned char " ++ name ++ "[] = {") "};" line
  (csv fields).mapM fun s => if s == "0" then some false else if s == "1" then some true else none

private def copy? (line : String) : Option (Nat × Nat) := do
  let [i,j] := (← inside? "rows[" ";" line).splitOn "].v.word = slot" | none
  return (← decimal? i,← decimal? j)

private def library? : String → Option Std.Library
  | "vive_channel_report();" => some .channel
  | "vive_publication_report();" => some .publication
  | "vive_transaction_report();" => some .transaction
  | _ => none

private def read? (parser : String → Option α) : Read (Option α) := do
  let line::ls ← get | return none
  let some value := parser line | return none
  set ls
  return some value

private def demand (what : String) (parser : String → Option α) : Read α := do
  if let some x ← read? parser then return x
  throw ("expected " ++ what ++ ", found " ++ (← get).head?.getD "end of service main")

private def literal (text line : String) := if text == line then some () else none
private def require (text : String) : Read Unit := demand text (literal text)
private def matchLine (text : String) : Read Bool := do return (← read? (literal text)).isSome

private def sequence (parser : String → Option α) : Lines → List α × Lines
  | line::ls =>
    if let some a := parser line then
      let (rest,left) := sequence parser ls
      (a::rest,left)
    else ([],line::ls)
  | [] => ([],[])

private def repeated (parser : String → Option α) : Read (List α) := do
  let (xs,ls) := sequence parser (← get)
  set ls
  return xs

private def fault : Read (Option (List Cleanup)) := do
  unless ← matchLine "if (status < 0) {" do return none
  let cleanup ← repeated disposal?
  require "return 2;"
  require "}"
  return some cleanup

private def publish : Read (Option Disclosure) := do
  let some yes ← read? (mask? "yes") | return none
  let no ← demand "refusal mask" (mask? "no")
  require "const unsigned char *mask = ok ? yes : no;"
  let copies ← repeated copy?
  let collect ← demand "receipt collection" (number? "vive_collect_receipts(rows, " ");")
  if let some n ← read? (number? "vive_report(ok, rows, " ", mask);") then
    return some ⟨yes,no,copies,collect,n,[]⟩
  let n ← demand "row reporter" (number? "vive_report_rows(ok, rows, " ", mask);")
  let libs ← repeated library?
  require "puts(\"}\");"
  return some ⟨yes,no,copies,collect,n,libs⟩

private def body : Read Wrapper := do
  require "int main(int argc, char **argv) {"
  require "if (!vive_config(argc, argv)) return 2;"
  let environment ← matchLine "if (!vv_ieee_admitted()) return 2;"
  let channel ← read? channel?
  let arguments ← repeated slot?
  let extent ← demand "row storage" (number? "struct vive_row rows[" "] = {0};")
  let initial ← demand "bank initialization" (number? "vive_init(rows, " ");")
  let call ← demand "worker invocation" worker?
  let failure ← fault
  let positive ← matchLine "bool ok = status > 0;"
  if !positive then require "bool ok = status;"
  let disclosure ← publish
  let cleanup ← repeated disposal?
  let zero ← matchLine "return 0;"
  if !zero then require "return ok ? 0 : 1;"
  require "}"
  return ⟨environment,channel,arguments,extent,initial,call,failure,
    if positive then .positive else .nonzero,disclosure,cleanup,if zero then .zero else .status⟩

def wrapper (text : String) (observe : Bool) : Except String Wrapper := do
  let some lines := preprocess text observe | throw "cannot preprocess service main"
  let (p,left) ← body.run lines
  unless left.isEmpty do throw "unexpected tokens after service main"
  return p

end Vive.C.Service.Parser
