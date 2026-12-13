# Import and return copyable records

The [current test programs](../../component/test_public_records.py) import
`shapes` as `sh`. The caller saves a `sh.Pair` inside a `sh.Bundle`,
replaces both originals and reads the saved fields. Two other callers project
fields directly from helper results and from a grouped value.

A selected record API describes its ordered fields and reachable domains.
The scalar wrapper's API exposes only `shapes.Wide`. Its dependency
context uses the caller's private qualifier `sh` to describe `sh.Wide`,
`sh.Pair`, `sh.Bundle` and `sh.Count`. The entry reader accepts
nested records as inputs and results. Imports can select only public names.
An equally shaped record declared elsewhere keeps its own nominal identity.

From the repository root, run the public and private record clients.

```sh
./dev check surface --test component.test_public_records component.test_scalar_records
```

The public client replays the [five original scalar histories](CASES.json)
on all three callers through the reference reader and native exports at
`-O0` and `-O2`. A trapped conversion leaves the caller's result untouched.

The [original contract](CONTRACT.md), [privacy addendum](PRIVATE-VISIBILITY-ADDENDUM.md)
and [projection study](informed/README.md) describe the earlier braced
language. See the [Surface specification](../../../spec/SPEC.md) for current
visibility and record rules.
