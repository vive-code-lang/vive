-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Profiles
import Vive.C.Scalar.Motion.Combined

namespace Vive.Compiler.Rendered.Motion
open C.Scalar.Motion.Combined (strategy)

abbrev Selected := @Profiles.Selected strategy
abbrev pair (cold : Target.Selected false emission proof) := Profiles.pair strategy cold
abbrev Closed := @Profiles.Closed strategy
abbrev Open := @Profiles.Open strategy
abbrev group := @Profiles.group strategy
abbrev hosted := @Profiles.hosted strategy
abbrev Second := @Profiles.Second strategy
abbrev second (cold : Artifact src root (Target.output false action) family policy) := Profiles.second strategy cold
abbrev Public := @Profiles.Public strategy
abbrev PublicHosted := @Profiles.PublicHosted strategy
abbrev readArtifact := @Profiles.readArtifact strategy
abbrev publicCall := @Profiles.publicCall strategy
abbrev hostedCall := @Profiles.hostedCall strategy

end Vive.Compiler.Rendered.Motion
