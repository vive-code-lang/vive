"""Different stored producer grants no loop permission to an active split call."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]
MAPPED_SUM = 'sealed variant ReaderSplitStep = Ok reader:Reader value:word | Err reader:Reader code:word\n'
MAPPED_SOURCE = 'mapped_step(take reader:Reader,kind:Kind)->Step = iteration_mapped;\n'
MAPPED_PROC = '''
# Independent stored result for the SAME Source Step, on an unused producer.
proc iteration_mapped in reader:Reader kind:word state?:ReaderSplitStep ok kind state err kind
  locals data:word
  call iteration_read reader data -> mapped_ok mapped_error
mapped_ok:
  inject state Ok reader data
  return ok
mapped_error:
  inject state Err reader data
  return ok
end
'''


def split_recipe(repo=ROOT):
    path = Path(repo)/'surface/tests/resources/iteration-local-transitions/split_discriminator.py'
    spec = importlib.util.spec_from_file_location('_mapped_other_split_base', path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def source(treatment, *, repo=ROOT):
    split = split_recipe(repo)
    text = split.source(treatment, repo=repo)
    return split.replace_exact(text, 'pub run(', MAPPED_SOURCE+'pub run(', 1)


def provider(*, repo=ROOT):
    split = split_recipe(repo)
    text = split.provider(repo=repo)
    return split.replace_exact(text, 'resource Reader handle:word\n',
                               'resource Reader handle:word\n'+MAPPED_SUM, 1)+MAPPED_PROC
