# Numeric definitions across package artifacts

Issue #472 extends the delivered public Source schemes across compiled package
interfaces. The initial profile transports self-contained pure all-T definitions:
one explicit numeric binder, value parameters and result exactly that binder.
Helper/import/provider/effect/owner/view closures remain outside this first
profile. Existing private templates and Source-only public schemes keep their
admission and limits.

The logical interface carries each required authored definition and canonical
declaring package/module identity. Definitions are semantic input, preserved even
when optional optimization summaries and concrete body publication are disabled.
The normal parser and numeric-template checks validate them; no second checker,
generic ABI or opaque serialized executable is introduced. Scheme-free logical
APIs should retain their existing wire shape. Multiple eligible definitions use
the existing finite budgets; do not introduce an arbitrary one-scheme limit.

Downstream wrappers demand ordinary fully resolved instances for their own
nominal domains. Instances need consumer package identity in physical names and
must be emitted in actual local source units. Their declaring scheme identity
remains canonical. Separately packed consumers must link without duplicate
instance symbols. Original schemes have no direct native entry.

Existing module semantic dependency observations include required definition
bytes. A body-only max/min change must invalidate demanded instances while
preserving its public header; optional summaries never substitute for this
freshness dependency. Reuse the incumbent cache identity mechanism.

The [independent packet](../tests/inference/package-numeric-schemes/README.md)
was frozen at `68a1fefef` before permission changes. Four old-tool baseline
commands pass: existing explicit controls and public Source scheme admit; the
package producer refuses its old role gate. New package admission, archive-only
Reference/native execution, joint consumer linking and same-cache mutation are
pending. No token, speed, size, authority or theorem gain is established.
