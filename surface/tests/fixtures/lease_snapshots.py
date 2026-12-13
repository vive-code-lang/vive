"""Record and variant snapshot clients share the same two lease lifetimes."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from .lease_histories import BIN, EXAMPLES, RESOURCES, observe_leases

COMMON = """pub import "support/leases.vive" as leases (Code, Gate)
import std.result (Result)
pub domain Mode = 0..=2
pub domain Score = 0..=999
domain Positive = 2..=9
record Pair left right:Positive derive copy forget
pub type Answer = Result<Score,Code>
fn number(pair:Pair):Score => Score(pair.left)*10 + Score(pair.right)
"""

PAYLOADS = {
    "record": """type Payload = Pair
fn start() => Pair(2,9)
fn other() => Pair(7,3)
fn replace() => Pair(9,2)
fn after() => Pair(3,7)
fn score(p:Payload) => number(p)?
""",
    "named": """variant Payload = Have pair:Pair | Short code:Positive derive copy forget
fn start() => Payload.Have(Pair(2,9))
fn other() => Payload.Short(7)
fn replace() => Payload.Short(9)
fn after() => Payload.Short(3)
fn score(val p:Payload):Score
  match p
    Have(pair) => return number(pair)?
    Short(code) => return Score(code)*10 + 3
""",
}

COMPUTE = """fn compute(gate:Gate, mode:Mode):Score
  current := start()?
  saved := current
  current = replace()?
  picked := selected(saved,gate,mode)?
  original := score(saved)?
  saved = after()?
  return picked + original + score(saved)? + score(current)?

"""

VISIT = """fn visit(number:leases.Port, gate:Gate, mode:Mode, keep:bool):Answer
  if !try invoke leases.acquire number held issue
    return Answer.Err(Code(issue))
  on fail
    invoke leases.unwind held either
    fail
  let pending:Answer
  if number == 1
    pending = visit(2,gate,mode,keep)?
  else
    pending = Answer.Ok(compute(gate,mode)?)
  if keep
    copy := pending
    prior:leases.Reply := match copy
      Ok(_) => leases.Reply.Ok(0)
      Err(code) => leases.Reply.Err(code)
    on fail fail
    return match leases.settle(move held, prior, false)?
      Ok(_) => pending
      Err(error) => Answer.Err(error)
  on fail fail
  match leases.finish(move held)?
    Ok(_) => return pending
    Err(error) =>
      return match pending
        Ok(_) => Answer.Err(error)
        Err(first) => Answer.Err(first)
pub fn run_plain(gate:Gate, mode:Mode):Answer => visit(1,gate,mode,false)?
pub fn run_keep(gate:Gate, mode:Mode):Answer => visit(1,gate,mode,true)?
"""


def client(shape, selection):
    return COMMON + PAYLOADS[shape] + selection + COMPUTE + VISIT


def check(source):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        shutil.copytree(EXAMPLES / 'support', work / 'support')
        path = work / 'client.vive'
        path.write_text(source)
        return subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)


def replay(packet, selection):
    histories = json.loads((RESOURCES / packet / 'CASES.json').read_text())['rows']
    for shape in PAYLOADS:
        rows = [row for row in histories if row['shape'] == shape]
        entries = ['run_plain', 'run_keep']
        replay_rows(client(shape, selection), entries, rows)


def replay_rows(source, entries, rows):
    for row, native, reference in observe_leases(source, entries, ('Gate', 'Mode'), rows):
        expected = row['expected']
        modeled = {'status': 'ok' if expected['returned'] else 'err', 'result': expected['words']}
        assert reference == modeled, (row['id'], reference, modeled)
        result = {
            'status': 'returned' if expected['returned'] else 'trap',
            'words': expected['words'] or [],
            'raw_words': [987654321, 987654322] if expected['raw_trap_preserves_output_words']
                         else expected['words'],
            'events': expected['events'],
            'finalizations': expected['finalizations'],
            'live': expected['live'],
        }
        assert native == result, (row['id'], native, result)
