# Separate the module profile from interface compression

**Informed amendment; new controls and API qualification are unrun.** The first
A2 pilot passed Source checking but failed comparison with the legacy API oracle:
imports select the documented module profile and qualify root nominal identities.
Preserve that failed pilot and the original design. This amendment changes
neither compiler rules nor the old expected fingerprint.

[S-MODULE migration](../../../../../spec/SPEC.md#s-module-001) distinguishes
import-free files from linked graphs. Import-free full `api()` includes private
declared domains/sums. Module full APIs expose the root public closure, with
qualified nominal identities. The original selected oracle contains only the
public Code/Reply/run closure; it is the basis for the independent module contract
in [api.json](api.json), not an observed A2 response.

## Two explicit strata

| Stratum | Arm | Pattern bindings | Imported interface |
| --- | --- | --- | --- |
| Legacy | A0 | No | No import |
| Legacy | A1 | Yes | No import |
| Module | A0M | No | Minimal empty marker |
| Module | A1M | Yes | Minimal empty marker |
| Module | A2 | No | Existing wrapper module |
| Module | A3 | Yes | Existing wrapper module |

A0M is exact frozen A0 with only `import q;` inserted after its module declaration.
A1M applies the same one-line insertion to exact frozen A1. Each adjacent q.vive is
the regular file containing exactly `module q;` and one newline. This real,
non-exporting module selects the same profile without pretending that an import
is a free flag. No local declaration, getter, branch or provider changes.

The module stratum now forms a full 2×2 design. Report legacy A1−A0 separately;
inside the module stratum compare A1M−A0M, A2−A0M, A3−A2 and A3−A1M. Report
A0M−A0 and A1M−A1 as separate migration controls. The marker and wrapper are
different actual setups, so their complete cost remains in those contrasts.

## Independently specified API and unchanged ABI

The module expected full and selected APIs are equal for these roots: exactly
public `run`, `host_algorithm.Code` and `host_algorithm.Reply`. Reply payloads
refer to `host_algorithm.Code`; alternative order remains Err then Ok. The six
imported wrapper functions remain callable private dependencies of the root,
not additional root exports. Private Count/CountRead/BitRead do not enter the
module's public closure merely because they are declared or imported.

Only Source nominal identifiers change. Profile, root module/function name,
ordered view parameters, Core host names and complete checked host schemas remain
unchanged. The Rust/Core public carrier still has Order then Index inputs and two
fresh success-only words; original36/controlled14 outcomes and Count limits stay
fixed. Qualification must check both APIs and the real emitted ABI.

`api.json` derives the module contract from the earlier selected oracle and
recomputes its existing canonical-JSON SHA-256 fingerprint. It does not infer
expected fields, schema or width from compiler output. The expected selected
legacy fingerprint remains
`60ad66be11250e1b6e70467af41535c793fca78f714318e0a8402b36cbb96f68`;
the independently authored module fingerprint is
`599acab08df482ecdda432d9b9ac3216ea9e9ec2e327c107ddf1e5a7f2b50b82`.
These are expected contracts, not observed admission results.

## Complete charging and qualification

Preserve the [original manifest](../manifest.json) and earlier negative control.
For primary module loads, charge each A0M/A1M complete source **including import**,
its complete marker, provider and original host. A2/A3 pay complete policy,
wrapper, provider and host. In the matched policy-plus-Count scope, charge W once
for every Surface arm; A0M/A1M additionally pay their marker. Core still pays its
complete two-entry K and common closure. Primary companion asymmetry and the
equal-Core-factoring restrictions remain unchanged.

Do not price a legacy full API query against a module selected query as a tooling
saving. Compare full with full or selected with selected, and disclose the
profile's namespace/privacy migration. Teaching, queries, the original failed
pilot and this repair remain real whole-agent costs even when excluded from
authored-file counts.

Review and freeze these new source/API controls before running them. Require
real Source full/selected APIs, provider and emitted Core admission, complete
schema/ABI checks and the unchanged independent behavior corpus. Keep failure
receipts and source/tool pins. No current qualification, source/token ratio,
performance result or whole-agent gain follows from this amendment.
