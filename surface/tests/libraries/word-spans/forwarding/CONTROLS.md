These are independent declaration/signature inventories, not passing Source
graphs. Root supplies every actual library and explicit-wrapper body after freeze.
Alias and explicit forms use separate directories but identical module identities.

Provider-free control (no Core prototypes/provider):

```vive
module word_forward_only;
import word_forward_flags as lib;
pub run = lib.flag(enabled:false);
```

Its explicit counterpart has exactly
`pub run(view words:Words)->Bool;` in the same module/import context.
Library inventory:

```vive
module word_forward_flags;
pub flag(view words:Words,enabled:Bool)->Bool;
```

The defined flag target returns enabled, so this control reuses the delivered
false-Bool empty-root behavior after explicitly removing the old window endpoints.

Nominal Words scalar control (no builtin Words root or Core provider):

```vive
module word_forward_nominal;
import word_forward_units as lib;
pub run = lib.identity();
```

Its explicit counterpart has exactly
`pub run(value:lib.Words)->lib.Words;` in the same module/import context.
Library inventory:

```vive
module word_forward_units;
pub domain Words=0..9;
pub identity(value:Words)->Words;
```

The defined identity target returns value. This is an informed shorthand/explicit
comparison against the old imported-nominal-Words-domain admission control, not
an exact reused source object or a new numerical runtime history. Its parameter
has scalar access, not view. The ordinary scalar forwarding path stays intact.
