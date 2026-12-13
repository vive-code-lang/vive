"""Inspect and edit the reader while preserving the public callers."""
from importlib import import_module
import json
import re
import subprocess

from surface.tests.fixtures.loop_cleanup import compile_observer
from surface.tests.fixtures.packages import ROOT

TESTS = ROOT / 'surface/tests'
PACKET = TESTS / 'context/scoped-recovery'
SOURCE = PACKET / 'reader.vive'
PROVIDER = TESTS / 'resources/failure-scope/loops/provider.vive'
HISTORIES = json.loads((PACKET / 'HISTORIES.json').read_text())['histories']
ADAPTER = import_module('surface.authoring.count-resource.adapters')
ORIGINAL = (TESTS / 'resources/count-iteration/preserved/provider.vive').read_text()


def stage(work, edition, *, source=SOURCE):
    provider = work / PROVIDER.relative_to(TESTS)
    provider.parent.mkdir(parents=True)
    provider.write_bytes(PROVIDER.read_bytes())
    path = work / source.relative_to(TESTS)
    path.parent.mkdir(parents=True)
    text = source.read_text()
    if edition == 'wrapper9-neighbor':
        text = text.replace('  return worker(Wide(work_code),true)?', '''  match worker(Wide(work_code),true)?
    Ok(_) => return Ok(9)
    Err(code) => return Err(code)''')
    if edition == 'shadow-neighbor':
        text = text.replace('      value := Byte(data)', '''      value := Byte(data)
      if true
        h:Code := 0
        seen:Code := h''')
    path.write_text(text)
    return path, provider


def model(provider, controls):
    text = ADAPTER.transform_provider(ORIGINAL, controls)
    text = re.sub(r'^(resource |proc )', r'pub \1', text, flags=re.M)
    provider.write_text(text.replace('private proc ', 'proc '))


def inspect(path, line, *, entry='worker'):
    result = subprocess.check_output([ROOT / 'vive', 'inspect', path, entry, f'line:{line}'])
    return json.loads(result)['sites']


def line_of(path, snippet):
    return next(i for i, line in enumerate(path.read_text().splitlines(), 1) if snippet in line)


def edit(path, action, *options):
    return json.loads(subprocess.check_output(
        [ROOT / 'vive', 'edit', action, path, '--entry', 'worker', *options]))

OBSERVER = '''import "reader.vive" as s

pub fn project(input:word) -> tag payload:word
  match s.run(s.Code(input))?
    Ok(value) => return 0,word(value)
    Err(code) => return 1,word(code)

pub fn observe(input reserved last:word) -> tag payload padding:word
  t,v := project(input)?
  return t,v,0
'''


def build(path, provider, domain):
    path.write_text(OBSERVER.replace('s.Code(input)', f's.{domain}(input)'))
    return compile_observer(path.parent, path, provider, ROOT / 'surface/authoring/count-resource/observer.c',
                            '-DVIVE_OBSERVER_REPORT')
