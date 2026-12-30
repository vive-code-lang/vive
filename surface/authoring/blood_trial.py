# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Public development fixtures, not held-out tasks, model usage or agent outcomes.

Run with the installed Vive CLI, tiktoken and a selected Blood release (Clang 16+).
The public programs stay fixed across releases. Their original reference is:
https://github.com/anomalyco/blood/tree/v0.0.26/docs/guide (5e39bf1df3).
"""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import tiktoken


@dataclass(frozen=True)
class Task:
    name: str
    cases: tuple
    blood: str
    familiar: str
    compact: str


# The expected answers are inputs to the grader, never to either program.
# Batches: 0 fits, 1 over capacity, 2 invalid width (even for zero items).
MAX = 2**64 - 1
BATCHES = Task('batches', (
    ((13, 6, 2), 1), ((12, 6, 2), 0), ((0, 6, 0), 0), ((0, 0, 1), 2),
    ((1, 0, MAX), 2), ((MAX, 2, 2**63), 0), ((MAX, 2, 2**63 - 1), 1),
), '''priv fn batches(items: u64, width: u64) -> u64 { 1 + (items - 1) / width }
pub fn solve(items: u64, width: u64, capacity: u64) -> u64 {
    if width == 0 { return 2 }
    if items == 0 { return 0 }
    if batches(items, width) > capacity { 1 } else { 0 }
}
''', '''fn batches(items:word, width:word):word => 1 + (items - 1) / width
pub fn solve(items:word, width:word, capacity:word):word
  if width == 0
    return 2
  if items == 0
    return 0
  return if batches(items, width) > capacity then 1 else 0
''', '''fn batches(items width:word):word => 1 + (items - 1) / width
pub fn solve(items width capacity:word):word
  if width == 0 return 2
  if items == 0 return 0
  return if batches(..) > capacity then 1 else 0
''')

# Debit: distinguish refusing zero from overdraft, even when the balance is zero.
DEBIT = Task('debit', (
    ((20, 7), 13), ((7, 7), 0), ((0, 0), 'err:1'), ((8, 0), 'err:1'),
    ((7, 8), 'err:2'), ((0, MAX), 'err:2'), ((MAX, 1), MAX - 1),
), '''pub struct Declined { pub code: u64 }
pub fn solve(balance: u64, amount: u64) -> u64 fails { Declined } {
    if amount == 0 { fail Declined { code: 1 } }
    if amount > balance { fail Declined { code: 2 } }
    balance - amount
}
''', '''pub fn solve(balance:word, amount:word) -> remaining:word ! code:word
  if amount == 0
    fail 1
  if amount > balance
    fail 2
  return balance -% amount
''', '''pub fn solve(balance amount:word) -> remaining:word ! code:word
  if amount == 0 fail 1
  if amount > balance fail 2
  return balance -% amount
''')

# Read a big-endian pair at a byte offset. Missing data returns a non-u16 marker.
FIELD = Task('field', (
    (('hex:123456', 0), 4660), (('hex:123456', 1), 13398), (('hex:ffff', 0), 65535),
    (('hex:0000', 0), 0), (('hex:123456', 2), 65536), (('hex:00', MAX), 65536),
), '''pub fn solve(src: [u8], offset: u64) -> u64 {
    let reader = std.bytes.Reader.new(src)
    if reader.skip(offset).is_none() { return 65536 }
    let .Some(value) = reader.u16_be() else { return 65536 }
    value.to_u64()
}
''', '''pub fn solve(src:bytes, offset:word):word
  if offset > src.len
    return 65536
  if src.len - offset < 2
    return 65536
  return src.u16be[@offset]
''', '''pub fn solve(src:bytes, offset:word):word
  on fail return 65536
  return src.u16be[@offset]
''')

# Longest affordable prefix of byte prices. Never skip an unaffordable item.
PREFIX = Task('prefix', (
    (('hex:03010401', 4), 2), (('hex:03010401', 3), 1), (('hex:03010401', 9), 4),
    (('hex:000001', 0), 2), (('hex:ff00', 254), 0), (('hex:ffff00', MAX), 3),
), '''pub fn solve(prices: [u8], budget: u64) -> u64 {
    let left = budget
    for i in 0..prices.len() {
        let price = prices[i].to_u64()
        if price > left { return i }
        left -= price
    }
    prices.len()
}
''', '''pub fn solve(prices:bytes, budget:word):word
  left := budget
  for i in 0..prices.len
    price := prices[i]
    if price > left
      return i
    left -= price
  return prices.len
''', '''pub fn solve(prices:bytes, budget:word):word
  left := budget
  for i, price in prices
    if price > left return i
    left -= price
  return prices.len
''')


def capture(work, *args):
    try:
        result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=90)
    except subprocess.TimeoutExpired as exc:
        return dict(exit=None, error='timeout', stdout=(exc.stdout or b'').decode(errors='replace'),
                    stderr=(exc.stderr or b'').decode(errors='replace'))
    except OSError as exc:
        return dict(exit=None, error=str(exc), stdout='', stderr='')
    return dict(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)


def reply(run):
    try:
        data = json.loads(run['stdout'] if run['exit'] == 0 else run['stderr'])
    except json.JSONDecodeError:
        return {}
    return data if isinstance(data, dict) else {}


def vive_cases(vive, path, cases):
    rows = []
    for inputs, answer in cases:
        wanted = (dict(status='ok', result=answer) if isinstance(answer, int) else
                  dict(status='err', result=None, error=int(answer.removeprefix('err:'))))
        run = capture(path.parent, vive, 'opt', 'probe', path.name, 'solve', '--', *map(str, inputs))
        data = reply(run)
        observed = {key: data.get(key) for key in ('reference', 'native')}
        passed = (run['exit'] == 0 and data.get('match') is True and
                  all(value == wanted for value in observed.values()))
        row = dict(inputs=inputs, expected=wanted, **observed, passed=passed)
        if not passed:
            row['probe'] = run
        rows.append(row)
    return dict(passed=all(row['passed'] for row in rows), cases=rows)


def blood_arg(value):
    if isinstance(value, int):
        return str(value)
    octets = bytes.fromhex(value.removeprefix('hex:'))
    return '[' + ', '.join(f'{byte}u8' for byte in octets) + ']'


def blood_cases(blood, path, task, cases):
    # A separate driver supplies the same inputs as opt probe. Capture native
    # answers rather than treating compiler or test-runner success as the oracle.
    work = path.parent
    driver = 'namespace trial\n'
    entry = 'solve'
    if task is DEBIT:
        entry = 'observe'
        driver += '''priv fn observe(balance: u64, amount: u64) -> str {
    try {
        let value = solve(balance, amount)?
        "$value"
    } catch { Declined { code } => "err:$code" }
}
'''
    driver += 'pub fn main() needs { std.sys.Stdio } fails { std.sys.IoError } {\n'
    for inputs, _ in cases:
        args = ', '.join(map(blood_arg, inputs))
        driver += f'    std.sys.Stdio.write_out("${{{entry}({args})}}\\n")?\n'
    (work / 'main.blood').write_text(driver + '}\n')
    build = capture(work, blood, 'build', '--dev', 'trial.main', '-o', 'observer')
    result = dict(build=build, passed=False, cases=cases)
    if build['exit'] == 0:
        run = capture(work, './observer')
        expected = ''.join(f'{answer}\n' for _, answer in cases)
        result.update(native=run, passed=run['exit'] == 0 and run['stdout'] == expected)
    return result


def measure(encoders, **parts):
    # Count each independent text once; do not concatenate across message edges.
    counts = {}
    for enc in encoders:
        values = {key: len(enc.encode_ordinary(text)) for key, text in parts.items()}
        counts[enc.name] = dict(**values, total=sum(values.values()))
    return counts


BAD = 'items / width'
FIX = '1 + (items - 1) / width'


def checked_repair(vive, path, encoders):
    """Restore one helper, then attempt to undo the fix with the old revision."""
    work = path.parent
    command = ['edit', 'inspect', path.name, '--entry', 'batches']
    inspected = capture(work, vive, *command)
    data = reply(inspected)
    result = dict(passed=False, inspect=inspected)
    revision = data.get('revision')
    if not (inspected['exit'] == 0 and revision and data.get('body') == '=> ' + BAD
            and data.get('validation') == 'surface-check-passed' and data.get('core_admission') == 'checked'):
        return result
    body = work / 'body.txt'
    apply = ['edit', 'apply', path.name, '--entry', 'batches', '--expect', revision, '--body-file', body.name]
    replacement = '=> ' + FIX
    body.write_text(replacement)
    applied = capture(work, vive, *apply)
    result['apply'] = applied
    # Use a stable logical executable name; the installed path is not an edit.
    result['tokens'] = measure(encoders, inspect_argv=json.dumps(['vive', *command], separators=(',', ':')),
                               context=inspected['stdout'], apply_argv=json.dumps(['vive', *apply], separators=(',', ':')),
                               body=replacement, response=applied['stdout'] + applied['stderr'])
    after = reply(applied)
    fixed = BATCHES.compact.encode()
    if not (applied['exit'] == 0 and after.get('status') == 'applied' and after.get('revision')
            and after['revision'] != revision and after.get('validation') == 'surface-check-passed'
            and after.get('core_admission') == 'checked' and path.read_bytes() == fixed):
        return result
    body.write_text(data['body'])
    stale = capture(work, vive, *apply)
    rejected = reply(stale)
    unchanged = path.read_bytes() == fixed
    result.update(stale=stale, unchanged=unchanged)
    if unchanged:
        probes = vive_cases(vive, path, BATCHES.cases)
        result.update(probes=probes, passed=probes['passed'] and stale['exit'] == 2
                      and rejected.get('status') == 'rejected' and rejected.get('code') == 'E_STALE')
    return result


def run(vive, blood, root, release):
    encoders = [tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')]
    versions = {key: capture(root, exe, '--version') for key, exe in [('blood', blood), ('vive', vive)]}
    banner = versions['blood']
    match = re.match(r'blood v?(\d+\.\d+\.\d+)(?:\s|$)', (banner['stdout'] + banner['stderr']).strip())
    ready = dict(blood=banner['exit'] == 0 and match is not None and match[1] == release,
                 vive=versions['vive']['exit'] == 0)
    report = dict(scope='Public development replay only. No model or held-out measurements.',
                  requested_blood_release=release,
                  accounting='Source counts cover definitions only; no namespace, manifest, drivers or probes. '
                             'Full-file edits count raw before/after text including the Blood namespace. '
                             'Checked edit counts compact JSON argv, CLI replies and body; '
                             'stale negative control excluded. No shell, model or transport framing.',
                  versions=versions, ready=ready, tiktoken=tiktoken.__version__, tasks={}, passed=all(ready.values()))
    for task in (BATCHES, DEBIT, FIELD, PREFIX):
        rows = report['tasks'][task.name] = {}
        for arm in ('blood', 'familiar', 'compact'):
            source = getattr(task, arm)
            row = rows[arm] = dict(source_tokens={enc.name: len(enc.encode_ordinary(source)) for enc in encoders})
            if not ready['blood' if arm == 'blood' else 'vive']:
                row.update(passed=False, skipped='missing or incompatible compiler; see versions')
                continue
            work = root / task.name / arm
            work.mkdir(parents=True)
            if arm == 'blood':
                (work / 'package.blood').write_text('Package { name: "trial" }\n')
                path = work / 'solve.blood'
                prefix = 'namespace trial\n'
            else:
                path = work / 'solve.vive'
                prefix = ''

            def observe(cases):
                if arm == 'blood':
                    return blood_cases(blood, path, task, cases)
                return vive_cases(vive, path, cases)

            if task is BATCHES:
                before = prefix + source.replace(FIX, BAD)
                path.write_text(before)
                # Floor division incorrectly admits 13 items into two batches of six.
                row['defect_reproduced'] = observe([((13, 6, 2), 0)])
                row['full_file_tokens'] = measure(encoders, context=before, replacement=prefix + source)
            path.write_text(prefix + source)
            row['after'] = observe(task.cases)
            row['passed'] = row['after']['passed'] and (task is not BATCHES or row['defect_reproduced']['passed'])
            report['passed'] &= row['passed']
            if task is BATCHES and arm == 'compact':
                # Start the checked edit from exactly the same defective file.
                path.write_text(before)
                report['checked_repair'] = checked_repair(vive, path, encoders)
                report['passed'] &= report['checked_repair']['passed']
    return report


def executable(name):
    # Subcommands run in isolated fixture directories.
    return os.path.abspath(name) if '/' in name else name


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive', type=executable)
    parser.add_argument('--blood', default='blood', type=executable)
    parser.add_argument('--blood-release', choices=('0.0.26', '0.0.27', '0.0.28'), default='0.0.26',
                        help='Require this compiler release; defaults to the original 0.0.26 control.')
    args = parser.parse_args()
    os.environ.update(BLOOD_TOOLCHAIN='local', BLOOD_OFFLINE='1')
    with TemporaryDirectory() as tmp:
        result = run(args.vive, args.blood, Path(tmp), args.blood_release)
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
