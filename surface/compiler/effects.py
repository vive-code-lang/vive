"""Bounded Source spawn authority; no runtime grant or general effect inference."""
from .model import fail


def validate(checked):
    """Propagate declared call requirements in the already-checked acyclic graph."""
    required = {}
    for name in sorted(checked.functions, key=checked.call_heights.get):
        fn = checked.functions[name]
        declared = getattr(fn, 'declared_effects', None)
        own = set(getattr(fn, 'intrinsic_effects', ()))
        for callee in checked.calls[name]:
            own.update(required[callee])
        # Public declarations are upper bounds and caller-visible requirements.
        # An explicit private bound also constrains its implementation.
        if fn.public or fn.module_only or getattr(fn, 'source_exported', False) or declared is not None:
            allowed = set(declared or ())
            if not own <= allowed:
                fail('S_EFFECT', 'function requires explicit spawn authority', fn.token)
        required[name] = own | set(declared or ())
    checked.required_effects = {name: tuple(sorted(value)) for name, value in required.items()}
