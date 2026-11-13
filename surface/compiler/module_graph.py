"""Structural rooted-DAG checks after complete module partition validation."""


def source_bodies(groups, *, allow_records=False):
    """Select ordinary bodies only; this is not a cached admission grant."""
    return all((allow_records or not group.records) and all(fn.body is not None and
        getattr(fn, 'forwarding', None) is None and getattr(fn, 'core_target', None) is None and
        getattr(fn, 'lexical', None) is None for fn in group.functions.values()) for group in groups)


def source_root(groups, require):
    from .modules import MAX_DEPTH, MAX_MODULES
    require(2 <= len(groups) <= MAX_MODULES)
    modules = {group.module for group in groups}
    require(len(modules) == len(groups))
    edges = {group.module: {target for _, target in group.aliases} for group in groups}
    roots = modules - set().union(*edges.values())
    require(len(roots) == 1)
    seen, active, depths = set(), set(), {}

    def visit(name):
        require(name not in active)
        if name in seen:
            return depths[name]
        active.add(name)
        depth = max((1 + visit(target) for target in edges[name]), default=0)
        require(depth <= MAX_DEPTH)
        active.remove(name)
        seen.add(name)
        depths[name] = depth
        return depth

    root, = roots
    visit(root)
    require(seen == modules)
    return next(group for group in groups if group.module == root)
