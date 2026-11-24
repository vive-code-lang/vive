# Pair-yielding iterator requirement and transport options

This note satisfies the joint delivery plan's section-2 requirement: identify
one concrete client need for both a stored key and value, try typed `std.map`
first, and state the result and ownership shape to agree with Core for
`drain_next` and `into_next` if the word hashmap is required.

## The requirement

A word-keyed catalog walk that prints every stored key with its value needs,
per entry, both the key and the value at the same time. Typed `std.map`
already serves this: `iter_next(view,cursor,key,value)` lends a key and value
until their last use, and `drain_next(held,key,value)` transfers one pair.
The typed route is the first recommendation; no word-hashmap transport is
needed for clients that can use typed keys and values.

## When the word hashmap is required

The word facades exist for word-domain programs where the key and value are
already words (IDs, offsets, packed handles). For those clients the pair has
no separate sum type today. Three transports were considered:

1. **Stored-variant transport** (the `map_remove_entry` pattern): a private
   named-sum `DrainYield { Ok(Key,Value), Err(Empty) }` whose success arm
   carries two payloads. The plain word-exit binding planner rejects two Core
   word outputs against one Result payload (`Provider/Prepare.lean` exit
   arity); the stored-variant path already handles two-payload successes for
   entry procedures. This is the recommended shape: it matches the qualified
   entry-procedure pattern and needs no Core change.
2. **Core pair-packing wrapper**: a Core procedure packing (key, value) into
   one word. Loses information for full-range words; rejected.
3. **Two separate results** (key-then-value calls): doubles the call count,
   cannot be atomic, and the second call can observe a mutated container.
   Rejected.

## Proposed contract (subject to the joint review)

```vive
pub sum DrainYield {
  Ok(Key, Value),
  Err(Empty)
}
pub drain_next(edit drain:Drain)->DrainYield = map_drain_next[word,word];
pub into_next(edit iter:MapInto)->MapIntoYield = map_into_next[word,word];
```

The Err arm is the exhaustion singleton; the Ok arm transfers both residents
exactly once. Custody follows the stored-variant precedent: each Ok payload
is an independent word transferred to the caller; the iterator/drain retains
no reference after the yield.

## Status

Typed `std.map` satisfies the demonstrated workflow. The word-hashmap
pair-yield transport above is drafted for the joint review with Core owners
before any facade landing.

## Disposition: hashmap projections are unsupported through this transport

Sol's implementation audit (2026-11-24) confirmed the borrowed-iterator
transport requires every carrier argument to be `.word`
(`anchoredCarrier` in `Provider/Prepare.lean`), while the genuine
`HashMapProjection<word,word,MapOnlyKeys>` / `MapOnlyValues` carriers
carry a fixed mode nominal as their third argument. The
`map_keys`/`map_values` acquisitions therefore refuse at admission and
the role never registers.

Disposition: the hashmap keys/values projections remain **unsupported**
through the lexical-iterator transport until the binder either
supports catalog-validated fixed-mode nominals (with complete carrier
equality and separate key/value gates) or Core provides word-only
projection wrappers. Do not claim they work through this path. The
deque `range` acquisition is unaffected (plain word arguments).
