"""Independent split-provider authority control; no compiler/runtime execution."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]
SPLIT_SUM = 'sum Step { Ok(Reader,Byte), Err(Reader,Code) }'
SPLIT_PROC = '''
# Both physical exits retain the Reader, kind and selected scalar result.
# Source TAKE transfers the old Reader into the corresponding Step payload.
proc iteration_split in reader:Reader kind:word data?:word ok reader kind data err reader kind data
  call iteration_read reader data -> split_ok split_error
split_ok:
  return ok
split_error:
  return err
end
'''
END_ARM = '''          End(next) => {
            match close_reader(next) {
              Err(code) => { return Err(code); }
              Ok(_) => { break; }
            }
          }
'''


def recipe(repo=ROOT):
    path = Path(repo)/'surface/tests/resources/iteration-local-transitions/sources.py'
    spec = importlib.util.spec_from_file_location('_split_transition_recipe', path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def replace_exact(text, old, new, count):
    if text.count(old) != count:
        raise ValueError('exact split discriminator sites differ: '+repr(old))
    return text.replace(old, new)


def source(treatment, *, repo=ROOT):
    base = recipe(repo)
    text = base.source(treatment)
    count = 3 if treatment=='unrolled' else 1
    text = replace_exact(text, 'sum Step { Data(Reader,Byte), End(Reader), Fault(Reader,Code) }', SPLIT_SUM, 1)
    text = replace_exact(text, '= iteration_step;', '= iteration_split;', 1)
    end = END_ARM.replace('break;', 'return Ok(total);') if treatment=='unrolled' else END_ARM
    text = replace_exact(text, end, '', count)
    text = replace_exact(text, 'Data(next,value) =>', 'Ok(next,value) =>', count)
    return replace_exact(text, 'Fault(next,code) =>', 'Err(next,code) =>', count)


def provider(*, repo=ROOT):
    # Preserve the maintained actor and retaining read implementation. The
    # added adapter has ordinary two-exit outputs, never a stored variant slot.
    return recipe(repo).native_provider(repo)+SPLIT_PROC
