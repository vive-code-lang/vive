# Private readonly input inference

These explicit and omitted-type editions differ only in the private resource
annotation. The access mode remains `view`; public and return contracts stay
explicit. Constraints must determine the exact Source resource nominal, never
select one by its shared Core carrier.

`PROBES.json` freezes the intended accepted/refused cases before implementation.
The vendored production vector module remains unchanged. Baseline: the explicit
control checks with exit 0; the omitted view type rejects with exit 2 S_RESOURCE.
Runtime qualification is pending.
