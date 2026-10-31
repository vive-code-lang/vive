"""Record the Surface compiler package used to produce a run."""


def compiler_sources(root):
    return sorted(path.relative_to(root).as_posix()
                  for path in (root / 'surface/compiler').rglob('*.py'))
