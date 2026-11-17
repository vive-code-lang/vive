"""Prospective phase-only finalizer-output refusal; fixtures, not execution."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]
BAD_SOURCE = 'bad_close_source(take owner:WriterClean)->Result[WriterDirty,Code] = bad_close;\n'
BAD_CORE = '''
# Typed transfer, deliberately unsuitable as an implicit terminal: it consumes
# the original Clean but creates an owned Dirty output on ordinary success.
# The failure-only code output is unreachable; no foreign callback is added.
proc bad_close in owner:Clean next?:Dirty code?:word ok next err code
  locals handle:word
  unpack owner handle
  pack next handle
  return ok
end
'''


def base(repo=ROOT):
    path = Path(repo)/'surface/tests/resources/iteration-local-phases/sources.py'
    spec = importlib.util.spec_from_file_location('_phase_bad_terminal_base', path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('one exact finalizer-output mutation required: '+repr(old))
    return text.replace(old, new, 1)


def source(treatment, *, repo=ROOT):
    original = base(repo).source(treatment)
    text = replace_once(original, 'resource WriterClean using close_clean;',
                        'resource WriterClean using bad_close_source;')
    text = replace_once(text, 'close_clean(take owner:WriterClean)',
                        BAD_SOURCE+'close_clean(take owner:WriterClean)')
    # Only the using target and unused prototype change. All explicit BODY
    # calls continue to settle with the original scalar close_clean operation.
    if text.count('bad_close_source(') != 1 or text.count('bad_close_source') != 2:
        raise ValueError('bad terminal must remain absent from explicit BODY calls')
    return text


def provider(*, repo=ROOT):
    text = base(repo).native_provider()
    if 'proc bad_close ' in text:
        raise ValueError('bad_close must be an additive provider declaration')
    return text+BAD_CORE


def materialize(directory, treatment, *, repo=ROOT):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    (directory/'source.vive').write_text(source(treatment, repo=repo))
    (directory/'provider.vive').write_text(provider(repo=repo))
    return directory/'source.vive'
