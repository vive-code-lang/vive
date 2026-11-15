"""Build commands and optional section layout for native Linux libraries."""

TRANSFORM_FLAGS = ('-Wl,--strip-all', '-Wl,-z,noseparate-code')
DIAGNOSTIC_FLAGS = ('-Wl,--fatal-warnings',)


def flags(layout):
    if layout is None:
        return []
    if layout != 'compact':
        raise ValueError('unsupported native link layout')
    # Enforce diagnostics before a linker can warn about an ignored -z option.
    return [*DIAGNOSTIC_FLAGS, *TRANSFORM_FLAGS]


def shared_library_command(cc, opt, runtime, header, sources, output, link_flags):
    """Link Core exports and retain pthread support for checked parallel groups."""
    # Clang can append an unconditional -lpthread after the user's linker scope
    # for -pthread. Select the Linux thread declarations and link that library
    # explicitly after the exports, preserving the driver's other dependencies.
    return [cc, '-std=c11', '-O' + opt, '-D_REENTRANT', '-fPIC', '-shared',
            '-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections', '-Wl,-z,defs',
            *link_flags, '-I', runtime, '-include', header, *sources,
            '-Wl,--push-state,--as-needed', '-lpthread', '-Wl,--pop-state', '-o', output]


def metadata(layout):
    flags(layout)
    return {} if layout is None else dict(link_layout=dict(
        name='compact', transform_flags=list(TRANSFORM_FLAGS),
        diagnostic_flags=list(DIAGNOSTIC_FLAGS)))
