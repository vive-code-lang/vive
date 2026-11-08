# One closed parser95df recipe: independent pre-code metadata contract

This packet is prospective, data-only and UNRUN. It precedes new recipe code.
It selects exactly one externally fixed source approval:

| Git | Repository path | Bytes | Git blob |
| --- | --- | ---: | --- |
| `3137b7300f52f69458f502fbaa36168aa303bb16` | `surface/tests/context/scope-origins/captured/parser95df/approval.json` | 15,882 | `b986224d996956bfdb54d78f4b0e4f695f54675c` |

APPROVAL-ORIGINAL.json preserves its exact bytes. A trusted installer selects
this object before reading offered profile data. Neither a worker request,
offered object, status field, parser name, variant or callback selects authority.
There is no arbitrary approval/revision parameter or registry fallback. Old
healthy, three-variant and late recipes and their captures remain unchanged.

## Fixed source correspondence

The complete ordered map has 43 members, 39 compiler members and 493,674 source
bytes. Every compiler address uses `ba0f27482f8a913a232a682c556bafc95e1cc716`.
Only the parser's source body differs from the historical compiler map:
22,712 bytes/blob `233854f3bfb2dbf6e8bafd6d1f3b404e8c5400dc`, rather than
22,295/blob `2410eaecd8943e5901de8abbe5ed6508cec9aac8`. The policy is separately
selected at `881116bcc693c2e8849bd70fe0a9eee412d8a2c4`, 4,889 bytes/blob
`d263b3788a793b035bb6d30f0d999b8953c81939`, under the parser95df physical
path. This is not approval for another policy with equal length. The remaining
three tool rows, 9,766-byte bootstrap and historical query/owner fields retain
their exact original addresses/objects. No current Core approval or new native
equivalence follows. The externally fixed complete record, including explanatory
and remaining-gate fields, is not a candidate-supplied self-approval.

## Small public recipe API recommendation

Use the old single-healthy recipe's three roles, with no variant parameter:

- `approved(root)` returns `(record, profile, approval_raw)` after exact fixed
  approval-byte authentication, complete record validation and one metadata
  batch. Returned records/profile must be fresh objects; caller mutation cannot
  change later expectations or a later returned value.
- `verify_offered_profile(root, offered)` accepts exactly the complete expected
  four-field data profile and otherwise refuses. Its success return remains
  `None`; it does not encode or write an installation.
- `capture(root, output)` remains a separately authorized prospective operation.
  It may reuse its one locally approved profile/record rather than invoking
  approved a second time. It then validates one complete payload batch before
  any Base64 encoding, directory creation or file write. Its eventual output
  roles remain installation directory plus metadata, as in the old recipe.

EXPECTED-PROFILE.json is the full independent expected data literal: exactly
`schema`, `namespaces`, `entrypoint`, `members`. Schema is
`vive-captured-profile/1`; namespaces are exactly `[surface, surface.tools]` in
that order; entrypoint is `surface.tools.worker`. Every ordered member is exactly
`{module, path=logical, package, blob}`. `package` is a Boolean, true only for
`surface.compiler`. Do not add synthetic namespace rows or physical/Git/byte
fields to this loader-compatible profile. Module names, paths and blobs are
nonempty strings; duplicate rows, altered order, missing/extra fields or members
refuse. Do not sort, coerce, focus or repair offered input. Full type-preserving
equality is required, including Bool versus integer and list versus mapping.

The original record has its exact thirteen keys and exact selected scalar/list
values. Each of its members has exactly module/physical/logical/package/git/blob/
bytes. Positive byte counts are true integers, not Bool/float; complete row order,
logical package paths, 39/43 counts, source sum, bootstrap and query records must
match the fixed record. Member addresses come only from that authenticated
record. Even an unchanged compiler body's old Git address is not a new address
selection. Offered profile data never supplies addresses or changes the record.

## Root-selected bounded batch transport

Root selected this transport before implementation. Metadata admission performs
one fixed `git show` approval read followed by one plain
`git cat-file --batch-check`. The exact stdin is fixtures/batch44.requests.bin:
43 member `git:physical` addresses in original order, then the separate bootstrap,
one LF per address. These fixed addresses contain no LF/NUL. Authenticate the
exact approval raw bytes before decoding that same buffer. A read of a different
object with equal parsed contents or length is insufficient.

Metadata stdout must equal the complete ordered 44 header records represented
by fixtures/batch44.check.bin. Each header is exactly ASCII
`<expected lower-case 40-hex OID> blob <expected canonical decimal length>\n`.
Its OID and size must equal that position's independently fixed record. Refuse
missing, unknown or duplicate objects, other object types, malformed headers,
wrong order/count, CRLF, truncation and extra output. Metadata admission does not
read source payloads. A plain explicit integer exit zero and empty binary stderr
are required; Bool/float zero is not an exit status. Python output types must be
exact bytes. Git host/config/process behavior remains an ordinary trusted input,
not an executable-authentication proof.

Capture adds exactly one plain `git cat-file --batch` using the same 44 addresses.
Each frame is its exact expected header, then exactly its declared payload byte
count, then exactly one LF delimiter. Use byte counts, not line splitting:
payloads may contain LF, NUL or header-looking data. Check every payload's Git
blob against the fixed OID and its exact source length. Only after all frames and
the empty tail validate may encoding/writes begin. Full source payload sum is
503,440 bytes (493,674 + bootstrap 9,766), excluding headers and 44 delimiters.
No filters, textconv, follow-symlinks, unordered or all-object mode is permitted.
No process count or performance observation is implied by the prospective two
metadata/three capture Git-call shapes.

fixtures/batch2.* is independent inert protocol data with two binary payloads;
their Git blob hashes identify those toy bytes, not source or a profile identity.
It exercises newline/NUL/header-looking payload handling without collecting or
executing source. BATCH-CONTROLS.json adds full44 metadata row controls and the
complete framing/type/header/OID/length/truncation/extra-output cases. A later
checker may adapt these immutable data operations to the chosen internal parser
names; expected answers must not come from implementation output.

## Refusal stages and finite gates

CONTROLS.json fixes one full-profile positive and 116 ordinary data refusals.
The equal-length fixture changes only raw byte2 space to TAB, preserves all
15,882 bytes and the complete parsed object, but must refuse as
`fixed external approval object differs` before projection. Other altered raw
approvals also refuse at that stage. Offered-profile faults refuse as
`external-member-approval`. These are expected categories, not claims that new
recipe messages already exist. Wrong parser/policy pairings and helper objects
are ordinary metadata controls, not fresh worker causal evidence.

A separate migration-provenance fixture, equal-profile-old-authored-sites-address,
changes only authored_sites.git from the selected ba0f revision to historical
5408. Both known addresses identify `cd6418605ec5b89e80e1065b6f3390bdb14a02f9`.
The raw record remains 15,882 bytes; every member blob and the complete projected
profile remain identical. The external record itself has different provenance
and must refuse at the fixed raw-record hash, before projection or any batch
lookup. This is distinct from the whitespace fixture's identical parsed record.
Root/peer supplied the known address correspondence; no Git read established it
within this data-authoring task. No altered record grants encoding authority.

The 53 batch refusals and four process-result refusals remain a distinct cohort
from those 116 ordinary refusals. Three batch positives are full44 metadata and
inert2 metadata/payload parsing. Each negative must follow a fresh positive in
future checks, retaining first failures. Tests must additionally observe the
exact requested address list and explicit number of read-only Git calls, and
exercise returned record/profile copy isolation. All Source/policy/helper/member
imports, network, encoder/capture calls and non-Git processes stay zero in the
future metadata-only qualification. No empty set of planned rows counts as pass.
No decoder or content returned by a future recipe may supply the expected
profile, raw record, object sequence or refusal answer.

Source code review, normal/-O fake metadata controls and separately selected
read-only Git intake precede any encoding. Known recipe source still does not
grant a profile identity, installation, live worker, query, native/Core admission,
public custody/editor authority, source-equivalence claim or whole-agent saving.
The parser migration's independently frozen diagnostics/valid/budget/path-binding
packet is unchanged and remains a separate later gate. No recipe, worker, policy,
Source/helper module, test or target ran while authoring this contract. Future
maintained handoff subject: `test(surface): freeze parser recipe metadata controls`.
