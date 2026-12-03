-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Profiles
import Vive.C.Scalar.Motion.Combined

namespace Vive.Compiler.Rendered.Motion
open C.Scalar.Motion.Combined (family)

abbrev Selected := @Profiles.Selected family
abbrev pair (cold : Target.Selected false emission proof) := Profiles.pair family cold
abbrev Closed := @Profiles.Closed family
abbrev Open := @Profiles.Open family
abbrev group := @Profiles.group family
abbrev hosted := @Profiles.hosted family
abbrev Second := @Profiles.Second family
abbrev second (cold : Artifact src root (Target.output false action) bodies policy) := Profiles.second family cold
abbrev Public := @Profiles.Public family
abbrev PublicHosted := @Profiles.PublicHosted family
abbrev readArtifact := @Profiles.readArtifact family
abbrev publicCall := @Profiles.publicCall family
abbrev hostedCall := @Profiles.hostedCall family

end Vive.Compiler.Rendered.Motion
