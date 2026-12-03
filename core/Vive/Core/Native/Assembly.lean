-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Emitter

namespace Vive.Core.Native

private def quoted (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- A feature macro can carry a fallback CPUID leaf, register and bit for
    baseline x86 binaries. Statically targeted binaries omit the probe. -/
private def dispatch (features : List Assembly.Feature) : List String := Id.run do
  let probes := features.filterMap fun
    | .compiler name (some bit) => some (name,bit)
    | _ => none
  if probes.isEmpty then return []
  let leaves := (probes.map (·.2.leaf)).eraseDups
  let query := leaves.flatMap fun leaf =>
    let bits := probes.filterMap fun (_,p) =>
      if p.leaf == leaf then some s!"({p.register.name} & (1u << {p.bit.val}))" else none
    ["      supported = supported && __get_cpuid_count(" ++ toString leaf ++ ", 0, &eax, &ebx, &ecx, &edx) && " ++
       String.intercalate " && " bits ++ ";"]
  return ["#if " ++ String.intercalate " || " (probes.map fun p => "!defined(" ++ p.1 ++ ")"),
    "  static unsigned char cached;", "  unsigned char capability = __atomic_load_n(&cached, __ATOMIC_RELAXED);",
    "  if (!capability) {", "      unsigned eax, ebx, ecx, edx;", "      bool supported = true;"] ++ query ++
    ["      capability = supported ? 2 : 1;", "      __atomic_store_n(&cached, capability, __ATOMIC_RELAXED);",
     "  }", "  if (capability != 2) break;", "#endif"]

private def Emitter.assemblyVariant (e : Emitter) (v : Assembly.Variant) : List String := Id.run do
  let used := v.instructions.toList.flatMap (fun line => Assembly.operands line.toList)
  let mut inputs := []
  let mut outputs := []
  let mut declarations := []
  let mut publish := []
  for (s,i) in e.proc.decl.args.zipIdx do
    let arg := "a" ++ toString i
    let value := if e.valueInputs.contains i then arg else "*" ++ arg
    if !s.live then
      let localName := "out" ++ toString i
      declarations := s!"  uint64_t {localName};" :: declarations
      outputs := s!"[{s.name}] \"=&r\" ({localName})" :: outputs
      publish := s!"  *{arg} = {localName};" :: publish
    else
      let bindings := if s.ty.isByteView then
        let view := arg ++ (if e.valueInputs.contains i then "." else "->")
        [(s.name,view ++ "data"), (s.name ++ "_len",view ++ "len")]
        else [(s.name,value)]
      for (name,expr) in bindings do
        if used.contains name then
          inputs := s!"[{name}] \"r\" ({expr})" :: inputs
  let guards := "!defined(VIVE_DISABLE_ASM)" :: ("defined(" ++ v.arch.macroName ++ ")") ::
    (v.features.filterMap fun
      | .compiler name none => some ("defined(" ++ name ++ ")")
      | _ => none)
  let cpu := v.features.filterMap fun
    | .cpu name => some s!"  if (!__builtin_cpu_supports({quoted name})) break;"
    | _ => none
  let clobbers := (["cc"] ++ (if e.proc.decl.args.any (·.ty.isByteView) then ["memory"] else []) ++ v.clobbers).eraseDups
  return ["#if " ++ String.intercalate " && " guards, "  do {"] ++ cpu ++ dispatch v.features ++ declarations.reverse ++
    (if e.fpEnvironment then ["  vv_ieee_control saved_env = vv_ieee_save();"] else []) ++
    ["  __asm__ volatile ("] ++ (v.instructions.toList.map fun line => "    " ++ quoted line ++ " \"\\n\\t\"") ++
    ["    : " ++ String.intercalate ", " outputs.reverse, "    : " ++ String.intercalate ", " inputs.reverse,
     "    : " ++ String.intercalate ", " (clobbers.map quoted) ++ ");"] ++
    (if e.fpEnvironment then ["  vv_ieee_restore(saved_env);"] else []) ++ publish.reverse ++ ["  return true;", "  } while (0);", "#endif"]

def Emitter.assemblyBody (e : Emitter) (prototype : String) (variants : List Assembly.Variant) : String :=
  let includes := if variants.any (fun v => v.features.any (· matches .compiler _ (some _))) then
    "#if defined(__x86_64__)\n#include <cpuid.h>\n#endif\n" else ""
  includes ++ prototype ++ " {\n" ++ String.intercalate "\n" (variants.flatMap e.assemblyVariant) ++ "\n  return false;\n}"

end Vive.Core.Native
