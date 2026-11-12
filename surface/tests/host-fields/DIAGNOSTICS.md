# Pre-implementation diagnostic adoption

Original proposed codes remain in CASES. Root adopts S_VIEW for stored host
aliases and host/resource mixtures, matching existing expression/preflight rules.
Malformed/unavailable host schema controls adopt S_TYPE from the existing
build_host_schemas ValueError boundary; S_LIBRARY remains the missing checked
provider/capability error. Other proposed codes are adopted unchanged. These
are pre-implementation protocol choices, not target-derived behavior values.
Fresh provider metadata and actual refusal tests remain required.
