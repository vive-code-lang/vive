"""Synthetic workspaces and Git reads for receipt validators."""
from contextlib import ExitStack, contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch


@contextmanager
def frozen_sources(evidence, *runners, inputs=None):
    """Give a simulated run the files its recorded revision actually contained."""
    with TemporaryDirectory() as d:
        root = Path(d).resolve()
        (root / ".local").mkdir()
        if inputs is None:
            inputs = ((name, evidence.frozen(name)) for name in evidence.FREEZES)
        for name, text in inputs:
            path = root / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(text)
        with ExitStack() as patches:
            for module in (evidence, *runners):
                patches.enter_context(patch.object(module, "ROOT", root))
            yield


def revision_reader(source, build, objects, *, prior=None):
    def read(*argv):
        if argv[:2] == ('rev-parse', '--verify'):
            revision = argv[2].removesuffix('^{commit}')
            if revision in (source, build):
                return revision + '\n'
        if argv == ('diff', build, source, '--', 'core'):
            return ''
        if argv[0] == 'rev-parse' and argv[1].startswith(source + ':'):
            return ''.join(objects[arg.removeprefix(source + ':')] + '\n' for arg in argv[1:])
        if prior is not None:
            return prior(*argv)
        raise ValueError('unexpected synthetic Git read: ' + repr(argv))

    return read
