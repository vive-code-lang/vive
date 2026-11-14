"""Controlled optional ELF layout; no Source or generated ABI authority."""

TRANSFORM_FLAGS = ('-Wl,--strip-all', '-Wl,-z,noseparate-code')
DIAGNOSTIC_FLAGS = ('-Wl,--fatal-warnings',)


def flags(layout):
    if layout is None:
        return []
    if layout != 'compact':
        raise ValueError('unsupported native link layout')
    # Enforce diagnostics before a linker can warn about an ignored -z option.
    return [*DIAGNOSTIC_FLAGS, *TRANSFORM_FLAGS]


def metadata(layout):
    flags(layout)
    return {} if layout is None else dict(link_layout=dict(
        name='compact', transform_flags=list(TRANSFORM_FLAGS),
        diagnostic_flags=list(DIAGNOSTIC_FLAGS)))
