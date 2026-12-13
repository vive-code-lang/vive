namespace Vive.Std

/-- Builtin libraries linked into this core. Importing a name admits its
    operations into the file's scope; ownership comes from its signatures. -/
inductive Library where
  | channel | publication | transaction
  deriving DecidableEq, Repr

def Library.all : List Library := [.channel, .publication, .transaction]

def Library.name : Library → String
  | .channel => "channel" | .publication => "publication" | .transaction => "transaction"

def Library.resolve (name : String) : Except String Library :=
  (all.find? (fun lib => lib.name == name)).elim (.error s!"unknown library '{name}'") .ok

def Library.requireImport (lib : Library) (imports : List Library) : Except String Unit :=
  if imports.contains lib then .ok () else .error s!"'{lib.name}' requires 'import std.{lib.name}'"

end Vive.Std
