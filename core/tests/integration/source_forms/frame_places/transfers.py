"""Follow split outputs through imports and check live field updates."""
import json
import subprocess

from caller import BIN, CASES, SOURCE, check_framed, run, run_cases


def imported_split(work):
    bridge = work/'bridge.vive'
    bridge.write_text("""import frame_places (split)
places: word
pub fn select_pair(val x) -> low high ! low
  invoke split(x, low, high)?
""")
    frame = work/'consumer.vive'
    frame.write_text("""import bridge (select_pair)
pub fn consume(x:word):word
  if try invoke select_pair(x, low, high)
    return high -% low
  else
    return low
""")
    inline = work/'inline.vive'
    inline.write_text("""import consumer (consume)
pub proc observe in val x:word out?:word ok = out err =
  call consume x out ?
  return ok
end
""")
    value = work/'value.vive'
    value.write_text("""import inline (observe)
pub fn apply(x:word):word
  invoke observe(x, out)?
  return out
""")
    run_cases(value, apply=CASES)
    snapshot = work/'split.vir'
    opt = [BIN/'vive', 'opt']
    subprocess.run([*opt, 'repro', value, 'apply', '--out', snapshot], check=True)
    bridge.unlink()
    obs = subprocess.check_output([*opt, 'replay', snapshot, 'apply', '--emit', 'reference', '--', '0'])
    assert json.loads(obs)['result'] == 7


def transfers(work):
    frame = work / SOURCE.name
    frame.write_text(SOURCE.read_text())
    caller = work / 'client.vive'
    caller.write_text('import frame_places (tagged)\n'
                      'pub proc client in val x:word out?:word ok = out err =\n'
                      '  call tagged x out ?\n  return ok\nend\n')
    run_cases(frame, rotate=[(1, 2), (1 << 63, 1)], swapped=[(3, 7), (25, 2**64 - 15)],
              rebound=[(0, 0), (3, 6)], staged=[(9, 12 << 8 | 9), (256, 11 << 8 | 12)],
              tagged=CASES, observed=[(0, 0), (4, 6), (2**64 - 1, 2**64 - 1)])
    for name in ('swapped', 'rebound', 'staged'):
        check_framed(frame, name)
    run_cases(caller, client=CASES)
    imported_split(work)
    # The second return argument still names the second place after a named first.
    frame.write_text(SOURCE.read_text().replace('low = x & 15, high = x >> 4', 'high = x & 15, x >> 4'))
    rejected = subprocess.run([BIN/'vive', 'check', frame], capture_output=True, text=True)
    assert rejected.returncode == 1 and "duplicate return destination 'high'" in rejected.stderr, rejected
    # Consuming an affine input on both paths invalidates a later release.
    frame.write_text(SOURCE.read_text().replace('ref.local(key, item)',
                                                 'drop(box)\n  ref.local(key, item)'))
    rejected = subprocess.run([BIN/'vive', 'check', frame], capture_output=True, text=True)
    assert rejected.returncode == 1 and 'box' in rejected.stderr, rejected


def live_fields():
    live = SOURCE.with_name('live_fields.vive')
    entries = {
        'measure': [(3, 16), (12, 12)],
        'scaled': [(0, 0), (3, 7)],
        'overwrite': [(0, 6), (7, 11)],
        'selected': [(0, 0), (1, 12)],
        'count_set': [(3, 0), (7, 2)],
        'positions': [(0, 141), (7, 841)],
    }
    run_cases(live, **entries)
    for name in entries:
        check_framed(live, name)


if __name__ == '__main__':
    run(transfers)
    live_fields()
