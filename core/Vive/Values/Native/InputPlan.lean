import Std.Data.HashMap.Basic

namespace Vive.Values.Native

/-- Formal positions passed by value, indexed by procedure name. -/
abbrev InputPlan := Std.HashMap String (List Nat)

end Vive.Values.Native
