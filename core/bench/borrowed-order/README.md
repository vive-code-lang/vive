# Borrowed comparison by priority

A typed-storage procedure can require `T:ord` to compare two `ref<T>` values. A record or resource can mark fields with `order`. Its comparison reads just those fields, in declaration order. Unmarked fields may hold a resource that its caller must explicitly settle.

```vive
resource Pending id:word
record Task<K,V> value:V order rank:K

proc compare_tasks<K:ord,V> in a:ref<Task<K,V>> b:ref<Task<K,V>> ordering?:word ok = ordering err =
  ref.cmp ordering a b
  return ok
end
```

A result of 0, 1 or 2 means less than, equal priority or greater than. An ordinary structural key also satisfies the ordering bound. Explicit ordering alone does not grant hashing, structural equality, owned `value.cmp`, implicit disposal or access to a private field. A private field can independently grant public read access with `read`.

Run `python3 bench/borrowed-order/check.py --sanitize` from `core/`. It checks 625 nested priority/tie cases and 53 reference outcomes. Six rejection cases cover hashing, equality, owned comparison, implicit disposal, an unordered selected field and a private projection. The expected result comes from an independent tuple comparison and observes both payloads after the loans close. [Vive example](priority.vive)
