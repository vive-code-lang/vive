"""Independent named-report publication policy over frozen iteration-local owners."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]
REPORT = 'pub sum Report { Ok(Total), Read(Code), Cleanup(Code), Both(Code,Code), Open(Code) }\n'


def base(repo=ROOT):
    path = Path(repo)/'surface/tests/resources/iteration-local-owners/sources.py'
    spec = importlib.util.spec_from_file_location('_report_iteration_owner_base',path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replace_exact(text, before, after, count):
    if text.count(before)!=count:
        raise ValueError('literal source sites differ: '+repr(before))
    return text.replace(before,after)


def source(treatment, *, repo=ROOT):
    old = base(repo)
    text = old.source(treatment)
    count = 3 if treatment=='unrolled' else 1
    text = replace_exact(text,'resource Reader using close_reader;\n',REPORT+'resource Reader using close_reader;\n',1)
    text = replace_exact(text,'pub run(limit:Count,mode:Mode)->Result[Total,Code]',
                         'pub run(limit:Count,mode:Mode)->Report',1)
    text = replace_exact(text,'\n      Err(code) => { return Err(code); }',
                         '\n      Err(code) => { return Open(code); }',count)
    text = replace_exact(text,'              Ok(_) => { return Err(code); }\n              Err(_) => { return Err(code); }',
                         '              Ok(_) => { return Read(code); }\n              Err(cause) => { return Both(code,cause); }',count)
    text = replace_exact(text,'              Err(code) => { return Err(code); }',
                         '              Err(code) => { return Cleanup(code); }',count)
    return text


def reference_source(script, *, repo=ROOT):
    return base(repo).reference_source(script)


def excluded_output_source(kind, *, repo=ROOT):
    text = source('count',repo=repo)
    if kind=='record-payload':
        text = replace_exact(text,REPORT,'pub record Meta { value:Total }\n'+REPORT.replace('Ok(Total)','Ok(Meta)'),1)
        return text.replace('return Ok(total);','return Ok(Meta(total));')
    if kind=='result-record':
        text = base(repo).source('count')
        text = replace_exact(text,'resource Reader using close_reader;','pub record Meta { value:Total }\nresource Reader using close_reader;',1)
        text = replace_exact(text,'pub run(limit:Count,mode:Mode)->Result[Total,Code]',
                             'pub run(limit:Count,mode:Mode)->Result[Meta,Code]',1)
        return text.replace('return Ok(total);','return Ok(Meta(total));')
    if kind=='nested-outcome':
        text = replace_exact(text,REPORT,'pub sum Inner { Item(Total) }\n'+REPORT.replace('Ok(Total)','Ok(Inner)'),1)
        return text.replace('return Ok(total);','return Ok(Item(total));')
    raise ValueError('unknown frozen output exclusion')
