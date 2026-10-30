import Vive.Identifier
import Vive.Values.ByteLayout
import Vive.Values.ByteRanges.Guards
import Vive.Values.CLayout.Types
import Vive.Values.Native.CSignatures
import Vive.Values.Native.Target
import Vive.Values.Optimize.LoadRunPlan

/-! Host signatures, argument checks and result publication for native value exports. -/
namespace Vive.Values.Native

namespace HostABI
open Target (clangX86Speed)

private def isSymbol (s : String) : Bool :=
  s.startsWith "vive_" && s.length > 5 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- The live inputs of an admitted host entry, in parameter order. -/
inductive Input where
  | word (index : Nat)
  | span (index : Nat)
  | bytes (index : Nat) (writable : Bool)

private def hostInput? (s : Slot) (i : Nat) : Option Input :=
  if !s.live then none
  else if s.ty == .span then some (.span i)
  else if s.ty.isByteView then some (.bytes i (s.ty == .mutbytes))
  else some (.word i)

private def Input.cParameters : Input → List String
  | .word i => [s!"uint64_t x{i}"]
  | .span i => [s!"const uint64_t *p{i}", s!"size_t n{i}"]
  | .bytes i writable => [(if writable then "" else "const ") ++ s!"uint8_t *p{i}", s!"size_t n{i}"]

structure ValueSignature where
  inputs : List Input
  fields : List String

/-- The caller owns the supplied storage. Each result is a writable word,
    so it must be disjoint from every other result and every nonempty view. -/
private def guardHostRanges (views : List (Slot × Nat)) (results : List String)
    (fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc)) (failure : String) : List String := Id.run do
  if views.isEmpty && results.length == 1 then return []
  let wordRange := fun n => n ++ ", sizeof *" ++ n
  let invalid := fun r => "!vv_byte_range_valid(" ++ r ++ ")"
  let overlaps := fun a b => "vv_byte_ranges_overlap(" ++ a ++ ", " ++ b ++ ")"
  let reject := fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";"
  let resultRows := ByteRanges.guardRows (fun _ => true) results
  let guards := resultRows.flatMap fun (n, rest) =>
    reject (invalid (wordRange n)) :: rest.map (fun b => reject (overlaps (wordRange n) (wordRange b)))
  let spanSizes := views.flatMap fun (s, i) =>
    if s.ty != .span then [] else
      let n := toString i
      let (helper, bound) := match minimum.filter (·.source == i) with
        | some m => ("vv_word_span_required", ", UINT64_C(" ++ toString (LoadRuns.maximum m.group.reads) ++ ")")
        | none => ("vv_word_span_size", "")
      ["  size_t b" ++ n ++ ";", reject ("!" ++ helper ++ "(p" ++ n ++ ", n" ++ n ++ bound ++ ", &b" ++ n ++ ")")]
  let rows := ByteRanges.guardRows (fun (s, _) => s.ty == .mutbytes) views
  let viewRange := fun (s : Slot) i => "p" ++ toString i ++ ", " ++
    (if s.ty == .span then "b" else "n") ++ toString i
  let pairs := resultRows.foldl (fun n row => n + row.2.length) 0 +
    rows.foldl (fun n row => n + results.length + row.2.length) 0
  if views.length ≥ 2 && pairs > views.length + results.length then
    let rangeName := fun name => "range_" ++ name
    let openRange := fun name extent =>
      let r := rangeName name
      ["  vv_addr_range " ++ r ++ ";", reject ("!vv_addr_range_open(&" ++ r ++ ", " ++ extent ++ ")")]
    let checkPair := fun a b => reject ("vv_addr_ranges_overlap(" ++ rangeName a ++ ", " ++ rangeName b ++ ")")
    let viewName := fun (i : Nat) => "p" ++ toString i
    let ranges := results.flatMap (fun name => openRange name (wordRange name)) ++
      views.flatMap (fun (s, i) => openRange (viewName i) (viewRange s i))
    let checks := resultRows.flatMap (fun (name, rest) => rest.map (checkPair name)) ++
      rows.flatMap fun ((_, i), rest) =>
        (results.map (checkPair (viewName i))) ++ rest.map fun (_, j) => checkPair (viewName i) (viewName j)
    return spanSizes ++ ranges ++ checks
  let viewGuards := fun (outRanges : List String) => Id.run do
    let checks := spanSizes ++ rows.flatMap fun ((s, i), partners) =>
      let r := viewRange s i
      let bounds := invalid r :: outRanges.map (overlaps r)
      reject (String.intercalate " || " bounds) :: partners.map (fun (t, j) => reject (overlaps r (viewRange t j)))
    if fixedReads && minimum.isNone then
      if let [(arg, i)] := views then
        if arg.ty == .span then
          return ["  if (n" ++ toString i ++ ") {"] ++ checks.map ("  " ++ ·) ++ ["  }"]
    return checks
  let separate := guards ++ viewGuards (results.map wordRange)
  let [_] := views | return separate
  if results.length < 3 then return separate
  let some bytes := byteExtent? (8 * results.length) | return separate
  let contiguous := fun (first : String) (rest : List String) =>
    String.intercalate " && " <| rest.zipIdx.map fun (ptr, i) =>
      s!"(uintptr_t){ptr} == (uintptr_t){first} + UINT64_C({8 * (i+1)})"
  let first :: rest := results | return separate
  let last :: prior := results.reverse | return separate
  let group := s!"result_group, UINT64_C({bytes})"
  return ["#if " ++ clangX86Speed,
          "  const uint64_t *result_group = NULL;",
          s!"  if ({contiguous first rest}) result_group = {first};",
          s!"  else if ({contiguous last prior}) result_group = {last};",
          "  if (vv_byte_range_valid(" ++ group ++ ")) {"] ++
    (viewGuards [group]).map ("  " ++ ·) ++ ["  } else", "#endif", "  {"] ++
    separate.map ("  " ++ ·) ++ ["  }"]

structure Wrapper where
  code : String
  header : Option String := none
  valueSignature : Option ValueSignature := none

private def resultTypeStart (symbol : String) : String :=
  let guard := "VV_RESULT_TYPE_" ++ symbol
  String.intercalate "\n" ["#ifndef " ++ guard, "#define " ++ guard, "struct " ++ symbol ++ "_result {", "  bool ok;", ""]

private def resultIncludes := "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"

def resultHeaderStart (symbol : String) : String := resultIncludes ++ resultTypeStart symbol

/-- Emit the host checks and publish result words after a successful call. -/
def exportWrapper (layout : Layout) (proc : CheckedProc) (symbol target : String)
    (mayFault fixedReads fpEnvironment : Bool) (valueInputs : List Nat) (protectCancellation embedded byValue : Bool) : Result Wrapper := do
  let entry := proc.decl
  unless isSymbol symbol do throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  let outputs ← entry.hostEntryResults
  let single := outputs.length == 1
  let results := outputs.zipIdx.map fun (_,i) => if single then "result" else "result" ++ toString i
  let args := entry.args.zipIdx
  let inputs := args.filterMap fun (s,i) => hostInput? s i
  let views := args.filter fun (s,_) => s.ty.isHostView
  let descriptors := views.map fun (s,i) =>
    let n := toString i
    "  " ++ layout.ctype s.ty ++
      " x" ++ n ++ " = { p" ++ n ++ ", n" ++ n ++ " };"
  let passed := args.map fun (_,i) => (if valueInputs.contains i then "x" else "&x") ++ toString i
  let invocation := target ++ "(" ++ String.intercalate ", " passed ++ ")"
  let failed := if mayFault then invocation ++ " != 1" else "!" ++ invocation
  let locals := outputs.map fun (_,i) => "  uint64_t x" ++ toString i ++ ";"
  let pointers := if byValue then [] else results
  let stores := (outputs.zip pointers).map fun ((_,i), n) => "  *" ++ n ++ " = x" ++ toString i ++ ";"
  let fields := if byValue then outputs.zipIdx.map (fun ((s, _), i) =>
    if Identifier.valid s.name then "out_" ++ s.name else "out" ++ toString i) else []
  let ret := if byValue then "struct " ++ symbol ++ "_result" else "bool"
  let signature := ret ++ " " ++ symbol ++ "(" ++ cParameters (inputs.flatMap Input.cParameters ++ pointers.map ("uint64_t *" ++ ·)) ++ ")"
  let typeDecl := if byValue then
    resultTypeStart symbol ++ String.intercalate "\n" (fields.map (fun f => "  uint64_t " ++ f ++ ";") ++ ["};", "#endif", ""])
    else ""
  let failure := if byValue then "(" ++ ret ++ "){0}" else "false"
  let success := if byValue then
    "(" ++ ret ++ "){ " ++ String.intercalate ", " (".ok = true" :: (fields.zip outputs).map
      (fun (f, (_, i)) => "." ++ f ++ " = x" ++ toString i)) ++ " }" else "true"
  let finish := if protectCancellation then
    let publish := if byValue then [] else ["  if (ok) {"] ++ stores.map ("  " ++ ·) ++ ["  }"]
    String.intercalate "\n" (["  int prior;", "  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return " ++ failure ++ ";",
      "  bool ok = !(" ++ failed ++ ");"] ++ publish ++
      ["  if (pthread_setcancelstate(prior, NULL)) abort();",
       "  return " ++ (if byValue then "ok ? " ++ success ++ " : " ++ failure else "ok") ++ ";", "}"])
    else "  if (" ++ failed ++ ") return " ++ failure ++ ";\n" ++ String.intercalate "\n" stores ++ "\n  return " ++ success ++ ";\n}"
  let guards := (if fpEnvironment then ["  if (!vv_ieee_admitted()) return " ++ failure ++ ";"] else []) ++
    guardHostRanges views pointers fixedReads (if fixedReads then LoadRuns.entryMinimum? proc else none) failure
  let code := typeDecl ++ (if embedded then "static inline " else "") ++ signature ++ " {\n" ++
    String.intercalate "\n" (guards ++ descriptors ++ locals) ++ "\n" ++ finish
  let header := if byValue && !embedded then some (resultIncludes ++
      typeDecl ++ signature ++ ";\n") else none
  return { code, header, valueSignature := if header.isSome then some ⟨inputs, fields⟩ else none }

end HostABI

def exportHeader (ieee : Bool) : String :=
  "#include \"values.h\"\n#include <string.h>" ++ (if ieee then "\n#include \"ieee.h\"" else "")

/-- Names used by the arithmetic support header and its generated libm calls. -/
def fpRuntimeSymbol (name : String) : Bool :=
  name.startsWith "vv_ieee_" || ["fma", "fmaf", "sqrt", "sqrtf"].contains name

end Vive.Values.Native
