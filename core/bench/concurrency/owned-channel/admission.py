"""Pair source-level concurrency misuses with admitted same-target controls."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
PASS = 'private proc noop in - ok - err -\n  return ok\nend\n'


def passing(ty, decl=''):
    return ('import storage\n' + decl + PASS +
            f'private proc visit in v:{ty} ok = err =\n  return ok\nend\n' +
            f'proc test in v:{ty} ok = err =\n  parallel visit v | noop -> done done done done done\n' +
            'done:\n  return ok\nend\n')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('--vive', type=Path, default=CORE / '.lake/build/bin/vive')
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    history = []

    def check(name, source, message=None):
        path = args.work / (name + '.vive')
        path.write_text(source)
        with subprocess.Popen([args.vive, 'check', path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            stdout, stderr = child.communicate(timeout=30)
            history.append([name, child.pid, child.returncode, stdout.strip(), stderr.strip()])
        (args.work / 'checks.json').write_text(json.dumps(history, indent=2) + '\n')
        if child.returncode != (1 if message else 0) or (message and message not in stderr):
            raise RuntimeError((name, stdout, stderr))

    owned = passing('buffer<word>')
    check('owned', owned)
    check('shared-actual', owned.replace('| noop ->', '| visit v ->'), 'disjoint actual slots')
    check('joined-byte-loan', passing('bytes'))
    check('shared-byte-capture', passing('bytes').replace('| noop ->', '| visit v ->'))
    check('exclusive-byte-capture', passing('mutbytes').replace('| noop ->', '| visit v ->'), 'disjoint actual slots')
    check('joined-word-span', passing('span'))
    nested = passing('Envelope', 'mobile resource Ticket id:word\nmobile record Envelope t:Ticket\n')
    check('declared-mobile', nested)
    check('structural-envelope', nested.replace('mobile record Envelope', 'record Envelope'))
    check('thread-affine-inside-mobile', nested.replace('mobile resource Ticket', 'resource Ticket'), 'is not mobile')
    threaded = passing('word', 'private foreign trusted threadsafe nounwind proc raw c channel_test_safe in v:word ok = err =\n')
    threaded = threaded.replace('  return ok\nend\nproc test', '  call raw v ?\n  return ok\nend\nproc test')
    check('nested-safe-provider', threaded)
    check('nested-unmarked-provider', threaded.replace('trusted threadsafe', 'trusted'), 'without the threadsafe contract')
    check('faulting-worker', owned.replace('  return ok\nend\nproc test', '  fault\nend\nproc test'), 'can fault')
    table = passing('word') + ('proc initializer in n:word ok = err =\n'
                                  '  tabulate u8 4\n  call test n ?\n  return ok\nend\n')
    check('table-cannot-erase-launch', table, 'cannot evaluate runtime parallel dispatch')
    outcomes = (HERE / 'outcomes.vive').read_text()
    check('four-custody-exits', outcomes)
    check('wrong-mixed-custody', outcomes.replace('left_only:\n  drop b', 'left_only:\n  drop a'), 'not definitely live')
    check('unstarted-lost-owner', outcomes.replace('unstarted:\n  drop b\n', 'unstarted:\n'), 'must be vacant')
    check('missing-unstarted', outcomes.replace('both left_only right_only neither unstarted','both left_only right_only neither'), 'unstarted labels')
    session = (HERE / 'session.vive').read_text().replace('../../../std/buffer_session.vive',
                os.path.relpath(CORE / 'std/buffer_session.vive', args.work))
    check('source-session', session)
    check('wrong-protocol-phase', session.replace('session_send<Header,word,Tail> tx h', 'session_send<Body,word,Tail> tx h'), 'expected')
    check('early-terminal', session.replace('session_abort_sender<Wire> tx else abort_first',
                                            'session_finish_sender tx else abort_first'), 'expected')
    check('stale-session-endpoint', session.replace('session_abort_sender<Tail> mid else abort_second',
                                                   'session_abort_sender<Wire> tx else abort_second'), 'not definitely live')
    check('wrong-message', session + ('\nproc wrong in tx:SessionSender<Wire> m:SessionMessage<Body,word> w:word next?:SessionSender<Tail> ok w next err =\n'
          '  call session_send<Header,word,Tail> tx m w next ?\n  return ok\nend\n'), 'expected')
    print(sum(not row[2] for row in history), 'positive,', sum(row[2] for row in history), 'rejected at intended sites')


if __name__ == '__main__':
    main()
