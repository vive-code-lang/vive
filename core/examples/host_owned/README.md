# Owning Rust values

This example uses the experimental owning Rust export profile. [owners.vive](owners.vive) and [owners.api](owners.api) select a Queue over the
ordinary Deque library and the independent [Pair](pair.vive). `opaque HostValue`
is a nominal, movable host value; Vive cannot inspect its Rust fields.

The [build/export guide](../../tools/host_owned/README.md) uses the opt-in
`nativeOwn` target, maintained renderer and [provider contract](../../tools/host_owned/PROVIDER.md).
[provider.rs](provider.rs) supplies one standalone Rust Value with String/Vec
payloads, target geometry, allocation and non-unwinding drop glue.
[main.rs](main.rs) uses generated safe bindings for loans, moves, refusal and
Pair's actual partial outcome. The maintained recipe passes ordinary and
generated-C ASan/UBSan builds on x86_64 Linux. Rust hosts and providers were
compiled without sanitizer instrumentation.

The first profile requires nonzero Sized+Unpin+'static values and whole-owner
shared references. It rejects inline opaque fields, resources, escaping borrows,
reachable Fault and foreign leaves. Raw no-transfer0 and worker Err1/Ok2 remain
separate. A thread-neutral provider plus transitive Rust Send permits migration;
controls remain !Sync. Safe forgetting may leak a disposable owner.
