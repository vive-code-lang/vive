# Captured declaration query

This packet freezes the next internal #307 execution boundary. Its
[independent cases](CASES.md) distinguish a **real Core query** from stand-ins
that exercise process, identity and failure handling. No query execution or
public facts basis is qualified merely by freezing this packet.

## Exact artifact, explicit trust

The [qualification approval](approval.json) selects the existing historical
`540c6c0c6` declarations artifact: 37,839,408 bytes, ordinary Git blob
`720751b17e2af30bb204c480952f007eec9962aa`. Its previously retained owner/build
record names 743 source/configuration/std files and 4,983,232 bytes. Verify the
actual record bytes and all selected metadata. These are historical provenance
inputs, not 743 freshly checked direct dependencies or a compiler-correctness
proof. A newer checkout does not silently change the named installation.

Capture the executable once into a Linux memfd with sealing enabled. Seal write,
grow, shrink and further seal changes; verify the sealed bytes against approved
size/blob. Retain an execution descriptor for the same sealed inode, closing the
writable view if necessary. Execute that descriptor directly, never the original
path, a shell, a PATH lookup or an implicit Lake build. Unsupported sealing or
descriptor execution is unavailable; it does not authorize a fallback.
The seals apply to the inode and remain enforced across its descriptors.
[Linux file sealing](https://man7.org/linux/man-pages/man2/F_GET_SEALS.2const.html),
[Python descriptor execution](https://docs.python.org/3.12/library/os.html#os.execve).

Use a named trusted stdlib bootstrap and trusted Python/stdlib installation.
A tiny explicit child launcher may inherit only the execution descriptor and
fixed primitive arguments. Record that launcher as an execution dependency.
Supply canonical cwd, closed stdin, fixed snapshot arguments and an explicit
environment (`LC_ALL=C`, `TZ=UTC` initially); inherit no loader or Lean settings.
[Python process arguments and environment](https://docs.python.org/3.12/library/subprocess.html#subprocess.Popen).
The kernel, dynamic loader/system libraries and owner build assertion remain
trusted. This is not a malicious-program sandbox or a hermetic native proof.

## Two checked observations

Initial and final `--snapshot` queries must execute the same sealed artifact.
Compare canonical entry, ordered complete provider closure and the **entire**
validated preserved interface, including unused declarations and unknown fields.
Use type-sensitive canonical JSON equality: Python's `True == 1` must not hide
a changed interface value. Existing envelope validation is not a semantic proof
of every metadata field. Preserve actual Core formal names `resource/data`;
do not impose the earlier synthetic `h/code` names on real snapshots.

Recheck the Source graph/options after the final query before returning facts.
No checked client artifact, provider operation, Reference/native application
execution or runtime event follows from a provider snapshot. Final checks give
bounded observation freshness; they cannot freeze a hostile filesystem forever.
Existing provider-edit revisions, query routes and default context stay intact.

Candidate ceilings: 64 MiB artifact, 128 provider files/4 MiB UTF-8 source,
32 MiB query stdout, 64 KiB stderr, 120 seconds per query and two queries per
request. Enforce process-stream limits before unbounded buffering or JSON
parsing; count final reply framing in the existing 16 KiB limit. Source rejection
(actual Core exit 65), query failure and successful facts are distinct. On any
failure, timeout, ambiguity or budget exhaustion publish no partial facts/basis.
The process deadline bounds stream observation and waiting. Artifact IO/hashing,
process creation, JSON decoding and OS termination are not a hard end-to-end
wall-clock guarantee; output caps are not a global memory sandbox. On an unfinished
request, kill the owned process group before reaping its leader: an exited leader
can leave an inherited pipe writer alive. Deliberately detached descendants are
outside this trusted-query boundary.

First qualify capture/seals/descriptor execution and bounded process outcomes.
Then qualify actual ordinary and retained Reader snapshots with their literal
masks. Stand-ins cannot replace that positive gate. Full provider/Source freshness,
captured-checker integration, opt-in context and actual edited-client
Surface → Core → Reference/native behavior follow separately.

Both language specs remain compatible: this internal tooling gate changes no
grammar, custody, public admission, ABI or default response. No SPEC/lock refresh,
token, latency, binary-size or native-proof claim follows. Preserve all resource
profiles, including SSH, and the minimum 2× whole-agent goal.

## Internal executor checkpoint

`surface/tools/sealed_query.py` implements approved ELF capture and direct
descriptor execution. It returns **unvalidated JSON**, not a provider snapshot
certificate or Source facts. Twelve named C protocol-control groups pass with
normal and optimized Python. They include actual stale-path replacement/deletion,
inode seals, exact output caps, malformed JSON, refusal/usage/signal outcomes,
lost/reused descriptors and the reproduced orphan-writer deadline failure.
Test executables are task-owned temporary outputs and are retired after use.

```sh
.venv/bin/python -m unittest surface.tests.component.test_sealed_query -v
.venv/bin/python -O -m unittest surface.tests.component.test_sealed_query -v
```

The controls require an actual C compiler and fail explicitly if unavailable.
They do not replace Q01. The separate real gate now passes at `7eed89a80`:
ordinary/retained literal interfaces and actual invalid-provider rejection use
five native query processes per normal/optimized driver mode, with zero builds
or provider operations. Downloaded exact native bytes also pass five replay
queries per mode. The
[qualification summary](../../../../docs/research/results/surface-custody-context/sealed-query-summary.json)
links both verified payload and notice assets and the restore/replay commands.
The complete snapshot/freshness/Source bridge remains separate work. This
standalone gate trusts the executor/launcher/Python path; the combined captured
tool-source profile is not yet qualified.
