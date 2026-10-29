# Opt-in map and set hash policies

Import `hash_policy.vive` to choose a builder when constructing a map or set. The collection owns it, and each lookup borrows it to compute the digest. A separate ordinary word map indexes the distinct digests and owns probing and table growth. An arena stores the original key/value pairs, including distinct keys with equal full digests. Removal returns an original pair and makes its slot available for reuse. The API accepts the key itself and has no entry point for caller-supplied precomputed digests. [Collection implementation](../../std/hash_policy.vive) · [Builder examples](policies.vive)

At `7b4ae56b`, 672 word histories and 66 owning map/set histories qualified against Rust 1.88 and fatal native sanitizers. In the owning cases, 30 physically denied insertions preserved the incoming offers. Sixty interleavings separately exercised two live policies. The Reference interpreter checked 64 word histories, all 66 owning histories and 16 interleavings. The checker rejected a crossed nominal builder and a returned value loan tied to the query. [Word histories](check.py) · [Owning histories](check_owners.py) · [Interleaved policies](check_dual.py)

The constructor receiver at `85f12008` denies each of the four physical backing allocations and retries with the returned builder. Across both families this gave 30 normal constructions and 96 refused constructions. The original salt allocation was released exactly once at collection drop. All 126 outcomes matched Reference, and a stock Rust constructor supplied the installed-builder fingerprint and minimum capacity. A separate 240-history comparison reserved space, removed alternating residents, reused the holes and drained the survivors across as many as seven waves. Both Rust and Vive made zero post-reserve allocation attempts for dispersed hashes, a single digest, and four digest groups. [Constructor and retry](check_constructor.py) · [Reserved churn](check_churn.py)

The default map source is identical to the sealed `0473353f` file. With the same client path and compiler, opt-in placement took 74.146 million compiler instructions against 74.140 million for the original file and 90.154 million for the inline proposal. Original and opt-in placement produced identical C (13,765 bytes) and identical optimized objects (3,392 bytes).

The following Callgrind counts cover the entire history, including setup, lookups and removal. They use `7b4ae56b` and the same Rust 1.88 controls. The associated intervals are instruction counts, not elapsed timing.

| Collection and input | Vive instructions | Rust instructions |
| --- | ---: | ---: |
| Map, 4,096 dispersed keys | 5,934,827 | 4,482,451 |
| Set, 4,096 dispersed keys | 3,896,360 | 2,369,726 |
| Map, 256 keys with one digest | 1,835,587 | 1,600,259 |
| Set, 256 keys with one digest | 1,643,447 | 1,519,469 |
