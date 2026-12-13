-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerPrototype

namespace Vive.Core.Native

private def quoted (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

private def auxKey (flag : String) : String :=
  if flag.startsWith "HWCAP2_" then "AT_HWCAP2" else "AT_HWCAP"

private def missing (macros : List String) : String :=
  String.intercalate " || " (macros.map fun name => "!defined(" ++ name ++ ")")

/-- Both probes answer for the process. Cache the conjunction once per
    alternative. A compiler target can establish every requirement statically. -/
private def dispatch (features : List Assembly.Feature) : List String := Id.run do
  let macros := features.filterMap fun
    | .compiler name (some _) | .hwcap name .. => some name
    | _ => none
  if macros.isEmpty then return []
  let probes := features.filterMap fun
    | .compiler _ (some bit) => some bit
    | _ => none
  let leaves := (probes.map (·.leaf)).eraseDups
  let query := leaves.flatMap fun leaf =>
    let bits := probes.filterMap fun p =>
      if p.leaf == leaf then some s!"({p.register.name} & (1u << {p.bit.val}))" else none
    ["      supported = supported && __get_cpuid_count(" ++ toString leaf ++ ", 0, &eax, &ebx, &ecx, &edx) && " ++
       String.intercalate " && " bits ++ ";"]
  let aux := features.flatMap fun
    | .hwcap name flag _ =>
      ["#ifndef " ++ name, s!"      supported = supported && (getauxval({auxKey flag}) & {flag});", "#endif"]
    | _ => []
  return ["#if " ++ missing macros,
    "  static unsigned char cached;", "  unsigned char capability = __atomic_load_n(&cached, __ATOMIC_RELAXED);",
    "  if (!capability) {"] ++
    (if probes.isEmpty then [] else ["      unsigned eax, ebx, ecx, edx;"]) ++
    ["      bool supported = true;"] ++ query ++ aux ++
    ["      capability = supported ? 2 : 1;", "      __atomic_store_n(&cached, capability, __ATOMIC_RELAXED);",
     "  }", "  if (capability != 2) break;", "#endif"]

/-- Expand half-open ranges only while emitting the GNU clobber list.
    Preserve the first occurrence, including the implicit clobbers. -/
private def registerList (names : List String) : String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut regs := #[]
  for name in names do
    let range := Assembly.registerRange? name
    let (bank,first,stop) := range.getD (name,0,1)
    for i in [first:stop] do
      let reg := if range.isSome then bank ++ toString i else bank
      unless seen.contains reg do
        seen := seen.insert reg
        regs := regs.push (quoted reg)
  return String.intercalate ", " regs.toList

private def dataDirective? (s : String) : Option (String × String) := do
  guard (s.startsWith ".")
  let [kind, value] := s.splitOn " " | none
  guard ([".byte", ".short", ".long", ".quad"].contains kind)
  guard (!value.isEmpty && value.toSubstring.all Char.isDigit)
  return (kind, value)

-- GCC estimates the inline cost of an asm block from its statement count.
-- Group adjacent numeric table entries of the same item width into one row.
private def assemblyRows (lines : Array String) : List String := Id.run do
  let mut rows : Array String := #[]
  let mut previous := ""
  for line in lines do
    if let some (kind, value) := dataDirective? line then
      if kind == previous then
        rows := rows.modify (rows.size - 1) (fun row => row ++ "," ++ value)
        continue
      previous := kind
    else
      previous := ""
    rows := rows.push line
  return rows.toList

private def Emitter.instructions (e : Emitter) (v : Assembly.Variant) : List String := Id.run do
  let used := v.references?.getD []
  let mut addresses := []
  let mut inputs := []
  let mut outputs := []
  let mut declarations := []
  let mut publish := []
  for (s,i) in e.proc.decl.args.zipIdx do
    let arg := "a" ++ toString i
    let borrowed := Foreign.assemblyView s.ty
    let scalar := if borrowed then "uint64_t" else e.layout.ctype s.ty
    let value := if e.valueInputs.contains i then arg else "*" ++ arg
    if !s.live then
      let localName := "out" ++ toString i
      declarations := s!"  {scalar} {localName};" :: declarations
      outputs := s!"[{s.name}] \"=&r\" ({localName})" :: outputs
      publish := s!"  *{arg} = {localName};" :: publish
    else
      let bindings := if borrowed then
        let view := arg ++ (if e.valueInputs.contains i then "." else "->")
        [(s.name,view ++ "data"), (s.name ++ "_len",view ++ "len")]
        else [(s.name,value)]
      for ((name,expr),j) in bindings.zipIdx do
        if used.contains name then
          let address := borrowed && name == s.name
          if address then addresses := s!"\"r\" ({expr})" :: addresses
          match v.inputMode? name with
          | none => inputs := s!"[{name}] \"r\" ({expr})" :: inputs
          | some .rm =>
            let snapshot := "in" ++ toString i
            declarations := s!"  const {scalar} {snapshot} = {expr};" :: declarations
            inputs := s!"[{name}] \"rm\" ({snapshot})" :: inputs
          | some .scratch =>
            let cursor := s!"scratch{i}_{j}"
            let init := if address then s!"uintptr_t {cursor} = (uintptr_t){expr}" else s!"{scalar} {cursor} = {expr}"
            declarations := s!"  {init};" :: declarations
            outputs := s!"[{name}] \"+&r\" ({cursor})" :: outputs
  let clobbers := (["cc"] ++ (if e.proc.decl.args.any (Foreign.assemblyView ·.ty) then ["memory"] else []) ++ v.clobbers)
  -- A store in the template can precede a word read. Expose the
  -- borrowed addresses to a compiler barrier after taking snapshots,
  -- so the optimizer cannot reuse a source cell as a later rm operand.
  let barrier := if v.inputModes.any (fun (n,m) => m == .rm && used.contains n) && clobbers.contains "memory" then
      ["  __asm__ volatile (\"\" : : " ++ String.intercalate ", " addresses.reverse ++ " : \"memory\");"]
    else []
  return declarations.reverse ++ barrier ++
    (if e.fpEnvironment then ["  vv_ieee_control saved_env = vv_ieee_save();"] else []) ++
    ["  __asm__ volatile ("] ++ ((assemblyRows v.instructions).map fun line => "    " ++ quoted line ++ " \"\\n\\t\"") ++
    ["    : " ++ String.intercalate ", " outputs.reverse, "    : " ++ String.intercalate ", " inputs.reverse,
     "    : " ++ registerList clobbers ++ ");"] ++
    (if e.fpEnvironment then ["  vv_ieee_restore(saved_env);"] else []) ++ publish.reverse ++ ["  return true;"]

/-- Keep runtime tests outside the function compiled for an optional ISA. -/
private def Emitter.assemblyVariant (e : Emitter) (v : Assembly.Variant) (i : Nat) :
    List String × List String := Id.run do
  let guards := "!defined(VIVE_DISABLE_ASM)" :: ("defined(" ++ v.arch.macroName ++ ")") ::
    (v.features.filterMap fun
      | .compiler name none => some ("defined(" ++ name ++ ")")
      | .hwcap name flag _ =>
        some s!"(defined({name}) || (defined(__linux__) && defined({auxKey flag}) && defined({flag})))"
      | _ => none)
  let cpu := v.features.filterMap fun
    | .cpu name => some name
    | _ => none
  let enabled := "#if " ++ String.intercalate " && " guards
  let checks := cpu.map fun name => s!"  if (!__builtin_cpu_supports({quoted name})) break;"
  let branch := fun body => [enabled, "  do {"] ++ checks ++ dispatch v.features ++ body ++ ["  } while (0);", "#endif"]
  if v.instructions.isEmpty then return ([], branch ["  return true;"])
  let body := e.instructions v
  let caps := v.features.filterMap fun
    | .hwcap name _ ext => some (name,ext)
    | _ => none
  if caps.isEmpty && (cpu.isEmpty || v.clobbers.isEmpty) then return ([], branch body)
  let suffix := s!"_asm{i}"
  let attr := fun targets => "__attribute__((target(" ++ quoted (String.intercalate "," targets) ++ ")))"
  let header := if caps.isEmpty then ["static inline " ++ attr cpu ++ " " ++ e.signature suffix ++ " {"]
    else
      let targets := (caps.map Prod.snd).eraseDups
      ["#if " ++ missing (caps.map Prod.fst), "#ifdef __clang__", attr targets, "#else",
       attr (targets.map ("+" ++ ·)), "#endif", "#endif", "static inline " ++ e.signature suffix ++ " {"]
  let leaf := [enabled] ++ header ++ body ++ ["}", "#endif"]
  let args := (if e.banked then ["banks"] else []) ++ (List.range e.argumentCount).map fun j => s!"a{j}"
  let call := e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " args ++ ")"
  return (leaf, branch ["  return " ++ call ++ ";"])

def Emitter.assemblyBody (e : Emitter) (prototype : String) (variants : List Assembly.Variant) : String :=
  let includes := if variants.any (fun v => v.features.any (· matches .compiler _ (some _))) then
    "#if defined(__x86_64__)\n#include <cpuid.h>\n#endif\n" else ""
  let caps := variants.flatMap fun v => v.features.filterMap fun
    | .hwcap name .. => some name
    | _ => none
  let headers := if caps.isEmpty then "" else
    "#if !defined(VIVE_DISABLE_ASM) && defined(__aarch64__) && defined(__linux__) && (" ++ missing caps ++
    ")\n#include <sys/auxv.h>\n#include <asm/hwcap.h>\n#endif\n"
  let parts := variants.zipIdx.map fun (v,i) => e.assemblyVariant v i
  includes ++ headers ++ String.intercalate "\n" (parts.flatMap Prod.fst ++ [prototype ++ " {"] ++
    parts.flatMap Prod.snd ++ ["  return false;", "}"])

end Vive.Core.Native
