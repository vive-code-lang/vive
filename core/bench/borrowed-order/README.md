# Borrowed comparison by priority

A function can require `T:ord` to compare two borrowed values of type `&T`. A record or resource can mark fields with `order`. Its comparison reads just those fields, in declaration order. Unmarked fields may hold a resource that its caller must explicitly settle.

```vive
resource Pending id:word
record Task<K,V> value:V order rank:K

fn compare_tasks<K:ord,V> a b:&Task<K,V> -> ordering:word ! ordering
  ref.cmp ordering a b
```

A result of 0, 1 or 2 means less than, equal priority or greater than. An ordinary structural key also satisfies the ordering bound. Explicit ordering alone does not grant hashing, structural equality, owned `value.cmp`, implicit disposal or access to a private field. A private field can independently grant public read access with `read`.

The [priority example](priority.vive) lends two tasks to a generic comparison. Like `! ordering` above, `! v` promises a result on failure, so the caller can continue on either exit with `invoke … either`. Once the loans end, it unpacks both tasks, reads their pending IDs and drops the ranks.

Run `python3 bench/borrowed-order/check.py --sanitize` from `core/`. It checks 625 nested priority and tie cases against both native and reference execution. Six rejection cases cover hashing, equality, owned comparison, implicit disposal, an unordered selected field and a private projection. The expected result comes from an independent tuple comparison and observes both payloads after the loans close.
