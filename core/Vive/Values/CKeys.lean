import Vive.Values.CLayout

/-! Structural key operations borrow their operands. Only layouts needed by a
    reachable hash or comparison get helpers. No C padding or heap address
    enters the hash; equality reads the same fields from both operands. -/
namespace Vive.Values.Native

private def keyName (l : Layout) (op : String) (t : Ty) :=
  "vv_key_" ++ op ++ "_" ++ toString (l.types.idxOf t)

private def Layout.foldKey (l : Layout) (t : Ty) (state place : String) : String :=
  if t == .word then "vv_hash_step(" ++ state ++ ", " ++ place ++ ")"
  else keyName l "fold" t ++ "(" ++ state ++ ", &(" ++ place ++ "))"

def Layout.hash (l : Layout) (t : Ty) (place : String) : String :=
  "vv_hash_finish(" ++ l.foldKey t "VV_HASH_SEED" place ++ ")"

def Layout.equal (l : Layout) (t : Ty) (a b : String) : String :=
  if t == .word then "((" ++ a ++ ") == (" ++ b ++ "))"
  else keyName l "equal" t ++ "(&(" ++ a ++ "), &(" ++ b ++ "))"

private partial def keyClosure (p : Checked) (seen : List Ty) (t : Ty) : Result (List Ty) := do
  if seen.contains t then return seen
  match t with
  | .word | .owner => return seen ++ [t]
  | .named .. =>
    return (← (← concreteFields p t).foldlM (fun out f => keyClosure p out f.ty) seen) ++ [t]
  | _ => throw ("not a structural key type: " ++ t.spelling)

private def emitKey (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let ty := l.ctype t
  let foldHead := "static inline uint64_t " ++ keyName l "fold" t ++ "(uint64_t h, const " ++ ty ++ " *p) {\n"
  let equalHead := "static inline bool " ++ keyName l "equal" t ++ "(const " ++ ty ++ " *a, const " ++ ty ++ " *b) {\n"
  match t with
  | .owner =>
    return foldHead ++ "  h = vv_hash_step(h, p->len);\n" ++
      "  for (size_t i = 0; i < p->len; ++i) h = vv_hash_step(h, p->data[i]);\n  return h;\n}\n" ++
      equalHead ++ "  return a->len == b->len && (!a->len || !memcmp(a->data, b->data, a->len * sizeof(*a->data)));\n}"
  | .named .. =>
    let fields := (← concreteFields p t).zipIdx
    let fold := fields.map fun (f,i) => "  h = " ++ l.foldKey f.ty "h" ("p->f" ++ toString i) ++ ";\n"
    let eqs := fields.map fun (f,i) => l.equal f.ty ("a->f" ++ toString i) ("b->f" ++ toString i)
    let eq := if eqs.isEmpty then "true" else String.intercalate " && " eqs
    return foldHead ++ String.join fold ++ "  return h;\n}\n" ++ equalHead ++ "  return " ++ eq ++ ";\n}"
  | _ => throw "unexpected native key helper"

def Layout.emitKeys (l : Layout) (p : Checked) (keys : List Ty) : Result String := do
  let deps ← keys.foldlM (keyClosure p) []
  return String.intercalate "\n" (← (deps.filter (· != .word)).mapM (emitKey p l))

end Vive.Values.Native
