-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout
import Vive.Core.Foreign.Parameters
import Vive.Core.Native.Integer

namespace Vive.Core.Native.Object

def rustType : Ty → String
  | .word | .fp .binary64 => "u64"
  | .octet => "u8" | .integer d => d.rep.spelling
  | .fp .binary32 => "u32" | .boolean => "bool"
  | t => objectName t

private def rustDeclaration (p : Checked) (t : Ty) : Result String := do
  let (repr,fields) ← match t with
    | .array n elem => pure ("C", [s!"pub data: [{rustType elem}; {n}],"])
    | .named name args => do
      let some r := p.records.find? (·.name == name) | throw s!"unknown product {name}"
      let align := r.alignment.elim "" fun a => s!", align({a})"
      let fields := (r.fieldsAt args).map fun f =>
        let label := if Identifier.valid f.name then f.name else Identifier.component f.name
        s!"pub field_{label}: {rustType f.ty},"
      pure ("C" ++ align, if fields.isEmpty then ["pub unused: u8,"] else fields)
    | _ => throw "expected an inline object"
  return "#[allow(non_camel_case_types)] #[repr(" ++ repr ++ ")] pub struct " ++
    objectName t ++ " { " ++ String.intercalate " " fields ++ " }"

/-- Host object pointers expose complete, suitably aligned native objects.
    Restricted integer values must be validated before checked code sees them. -/
partial def checks (shape : ObjectShape) (x failure : String) (depth : Nat := 0) (raw := false) : List String :=
  match shape with
  | .scalar (.integer d) => (Integer.invalid d x).map fun t => "if (" ++ t ++ ") " ++ failure
  | .scalar .boolean => if raw then [s!"if (*(const unsigned char *)&({x}) > 1) {failure}"] else []
  | .scalar _ => []
  | .product _ fs => fs.zipIdx.flatMap fun (f,i) => checks f s!"{x}.f{i}" failure depth raw
  | .array n elem =>
    let i := s!"index{depth}"
    let body := checks elem s!"{x}.data[{i}]" failure (depth+1) raw
    if body.isEmpty then [] else
      [s!"for (size_t {i}=0; {i}<{n}; ++{i}) " ++ "{ " ++ String.intercalate " " body ++ " }"]

def isView (ty : Ty) := ty matches .view .. | .slice _ | .ref _

def inputChecks (p : Checked) (s : Slot) (i : Nat) (failure : String) : Result (List String) := do
  unless s.live do return []
  let check := fun t x => do
    let shape ← ObjectShape.ofType p.records t
    pure (checks shape x ("return " ++ failure ++ ";"))
  match s.ty with
  | .ref elem => check elem s!"(*x{i})"
  | .slice elem =>
    let body ← check elem s!"p{i}[at]"
    if body.isEmpty then return []
    return [s!"for (size_t at=0; at<n{i}; ++at) " ++ "{ " ++ String.intercalate " " body ++ " }"]
  | .integer _ | .array .. | .named .. => check s.ty s!"x{i}"
  | _ => return []

private def aggregates (p : Checked) (roots : List Ty) : Result (List Ty) := do
  if roots.isEmpty then return []
  return (← reachableTypes p roots).filter fun t => t matches .array .. | .named ..

def declarations (p : Checked) (l : Layout) (args : List (Slot × Nat)) :
    Result (List String × List String) := do
  let roots := args.filterMap fun (s,_) => match s.ty with
    | .view _ e | .slice e | .ref e => some e
    | .array .. | .named .. => some s.ty
    | _ => none
  if roots.isEmpty then return ([],[])
  for t in roots do discard <| ObjectShape.ofType p.records t
  let aggregates ← aggregates p roots
  return (← aggregates.mapM (objectDeclaration p l), ← aggregates.mapM (rustDeclaration p))

def providerObjects (p : Checked) (l : Layout) (providers : List (String × List Foreign.Param)) : Result (List String) := do
  let roots := providers.flatMap fun (_,params) => params.filterMap Foreign.Param.objectType?
  (← aggregates p roots).mapM (objectDeclaration p l)

end Vive.Core.Native.Object
